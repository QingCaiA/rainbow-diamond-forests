import Rainbow.Accounts
namespace Rainbow.Ports
open Finset

variable {n : ℕ}

/-- Local names 0,1 are spine vertices. Local names 2,3 are pages. -/
abbrev Point (n : ℕ) := Fin n × Fin 4

/-- Each block can have one edge down to an earlier block.
The lower endpoint may be the same for arbitrarily many edges. -/
structure Frame (n : ℕ) where
  exit : Fin n → Fin 4
  joins : Point n → Point n → Prop
  less : ∀ x y, joins x y → y.1.val < x.1.val
  port : ∀ x y, joins x y → x.2 = exit x.1
  unique : Single joins

def diamond (x y : Fin 4) := x ≠ y ∧ (x.val < 2 ∨ y.val < 2)



def join (B : Frame n) (x y : Point n) := B.joins x y ∨ B.joins y x

def net (B : Frame n) (x y : Point n) :=
  (x.1 = y.1 ∧ diamond x.2 y.2) ∨ join B x y

def Spare (B : Frame n) : Prop :=
  ∀ x y, B.joins x y → x.2 ≠ 1 ∧ y.2 ≠ 1

def Used (B : Frame n) (i : Fin n) (x : Fin 4) := ∃ y, join B (i,x) y

def Compatible (B : Frame n) := ∀ i, ¬ (Used B i 2 ∧ Used B i 3)

variable {B : Frame n} {x y z : Point n} {i : Fin n}

lemma join.flip (h : join B x y) : join B y x := h.symm

lemma net.flip (h : net B x y) : net B y x := by
  rcases h with ⟨e,u,a⟩|j
  · exact .inl ⟨e.symm,u.symm,a.symm⟩
  exact .inr j.flip

lemma net.loop (B : Frame n) (x : Point n) : ¬ net B x x := by
  rintro (⟨_,h,_⟩|h|h)
  · exact h rfl
  · exact (lt_irrefl _) (B.less _ _ h)
  exact (lt_irrefl _) (B.less _ _ h)

def steps (a b : ℕ) := a+1 = b ∨ b+1 = a


/-- Replace every block by a path, ordered by its four positions. -/
def track (B : Frame n) (p : Fin n → Fin 4 → Fin 4) (x y : Point n) :=
  (x.1 = y.1 ∧ steps (p x.1 x.2).val (p y.1 y.2).val) ∨ join B x y

noncomputable def gap (a b : Fin 4) := a.val - b.val + (b.val - a.val)

noncomputable def level (B : Frame n) (p : Fin n → Fin 4 → Fin 4) (x : Point n) : ℕ :=
  4*x.1.val + gap (p x.1 x.2) (p x.1 (B.exit x.1))

variable {p : Fin n → Fin 4 → Fin 4}

lemma prior (h : B.joins x y) (p : Fin n → Fin 4 → Fin 4) : level B p y < level B p x := by
  have := B.less _ _ h
  unfold level gap
  omega

lemma side (d : Down (track B p) (level B p) x y) :
    B.joins x y ∨ (x.1 = y.1 ∧ x.2 ≠ B.exit x.1 ∧
      steps (p x.1 x.2).val (p y.1 y.2).val) := by
  rcases d with ⟨⟨e,l⟩|j|j,k⟩
  · right
    refine ⟨e,?_,l⟩
    intro a
    unfold level at k
    rw [a,e] at k
    unfold gap at k
    omega
  · exact .inl j
  exact (not_lt_of_ge (prior j p).le k).elim

theorem track_rank (B : Frame n) (p : Fin n → Fin 4 → Fin 4)
    (inj : ∀ i, Function.Injective (p i)) : Ranked (track B p) (level B p) := by
  constructor
  · rintro x y (⟨e,l⟩|j)
    · exact .inl ⟨e.symm,l.symm⟩
    exact .inr j.flip
  · rintro x y (⟨e,l⟩|j|j)
    · unfold steps at l
      unfold level gap
      rw [e] at l ⊢
      omega
    · exact (prior j p).ne'
    exact (prior j p).ne
  intro x y z a b
  rcases side a with j|⟨e,o,l⟩ <;> rcases side b with k|⟨d,v,h⟩
  · exact B.unique _ _ _ j k
  · exact (v (B.port _ _ j)).elim
  · exact (o (B.port _ _ k)).elim
  have ay := a.2
  have az := b.2
  apply Prod.ext (e.symm.trans d)
  apply inj x.1
  apply Fin.ext
  unfold level gap at ay az
  unfold steps at l h
  rw [← e] at ay l
  rw [← d] at az h
  omega

/-- The five choices of an edge, with a path and complementary matching. -/
noncomputable def hub (b : Fin 5) : Fin 4 := if b.val < 3 then 0 else 1
noncomputable def tip (b : Fin 5) : Fin 4 := if b = 2 ∨ b = 4 then 3 else 2
noncomputable def other (b : Fin 5) : Fin 4 := if tip b = 2 then 3 else 2
noncomputable def partner (b : Fin 5) : Fin 4 := if hub b = 0 then 1 else 0

noncomputable def place (b : Fin 5) (x : Fin 4) : Fin 4 :=
  if x = hub b then 1 else if x = partner b then 2 else if x = tip b then 0 else 3

def red (b : Fin 5) (x : Fin 4) := x = hub b ∨ x = (if b = 0 then 1 else tip b)

def pair (b : Fin 5) (x y : Fin 4) :=
  diamond x y ∧ ¬ steps (place b x).val (place b y).val

noncomputable def next (b : Fin 5) (x : Fin 4) : Fin 4 :=
  if b = 0 then (if x = 0 then 2 else if x = 2 then 1 else if x = 1 then 3 else 0)
  else if x = partner b then other b else if x = other b then hub b else partner b

def Local (B : Frame n) := ∀ i, ∃ a b : Fin 4, diamond a b ∧
  ∀ z, Used B i z → z = a ∨ z = b

theorem select (B : Frame n) (h : Local B) :
    ∃ f : Fin n → Fin 5, ∀ x y, join B x y → red (f x.1) x.2 := by
  have all : ∀ x y, diamond x y → ∃ b, red b x ∧ red b y := by
    unfold diamond red
    decide
  have pick (i) : ∃ b, ∀ z, Used B i z → red b z := by
    obtain ⟨x,y,d,v⟩ := h i
    obtain ⟨b,a,c⟩ := all _ _ d
    refine ⟨b,?_⟩
    intro z u
    rcases v z u with rfl|rfl <;> assumption
  choose f good using pick
  exact ⟨f,fun x y j => good x.1 x.2 ⟨y,j⟩⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
theorem table :
    (∀ b x y, place b x = place b y → x = y) ∧
    (∀ b x y z, pair b x y → pair b x z → y = z) ∧
    (∀ b x y, pair b x y → pair b y x) ∧
    (∀ b x y, pair b x y → (red b x ↔ ¬ red b y)) ∧
    (∀ b x y, diamond x y → ¬ (red b x ∧ red b y) → next b x = y ∨ next b y = x) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> simp (config := {failIfUnchanged := false}) only [pair,red,steps,diamond] <;> decide

def matching (f : Fin n → Fin 5) (x y : Point n) :=
  x.1 = y.1 ∧ pair (f x.1) x.2 y.2

def marks (f : Fin n → Fin 5) (x : Point n) := red (f x.1) x.2

def localPay (f : Fin n → Fin 5) (x y : Point n) :=
  x.1 = y.1 ∧ next (f x.1) x.2 = y.2

theorem cut (B : Frame n) (f : Fin n → Fin 5) :
    Split (net B) (track B (fun i => place (f i))) (matching f)
      (level B (fun i => place (f i))) (marks f) := by
  obtain ⟨a,b,c,d,_⟩ := table
  refine ⟨track_rank _ _ (fun i _ _ => a _ _ _),?_,?_,?_,?_⟩
  · rintro x y z ⟨e,u⟩ ⟨l,v⟩
    exact Prod.ext (e.symm.trans l) (b _ _ _ _ u v)
  · rintro x y ⟨e,u⟩
    exact ⟨e.symm,by rw [← e];exact c _ _ _ u⟩
  · rintro x y ⟨e,u⟩
    unfold marks
    rw [← e]
    exact d _ _ _ u
  rintro x y (⟨e,u⟩|j)
  · by_cases h : steps (place (f x.1) x.2).val (place (f x.1) y.2).val
    · exact .inl (.inl ⟨e,by rw [← e];exact h⟩)
    exact .inr ⟨e,u,h⟩
  exact .inl (.inr j)

theorem local_of_spare (a : Spare B) (b : Compatible B) : Local B := by
  intro i
  have avoid (z) (u : Used B i z) : z ≠ 1 := by
    obtain ⟨y,j⟩ := u
    exact j.elim (fun e => (a _ _ e).1) (fun e => (a _ _ e).2)
  by_cases p : Used B i 3
  · refine ⟨0,3,by unfold diamond; decide,?_⟩
    intro z u
    have e := avoid _ u
    have t : z ≠ 2 := fun eq => b i ⟨eq ▸ u,p⟩
    omega
  refine ⟨0,2,by unfold diamond; decide,?_⟩
  intro z u
  have e := avoid _ u
  have t : z ≠ 3 := fun eq => p (eq ▸ u)
  omega

theorem accept_local (b : Local B) : Pass univ (net B) := by
  obtain ⟨f,yes⟩ := select B b
  refine ⟨marks f,(cut B f).accept _ (J:=localPay f) ?_ ?_⟩
  · rintro x y z ⟨e,p⟩ ⟨d,q⟩
    exact Prod.ext (e.symm.trans d) (p.symm.trans q)
  rintro x y (⟨e,h⟩|j) no
  · unfold marks at no
    rw [← e] at no
    rcases table.2.2.2.2 _ _ _ h no with l|l
    · exact .inl ⟨e,l⟩
    exact .inr ⟨e.symm,by rw [← e];exact l⟩
  exact (no ⟨yes _ _ j,yes _ _ j.flip⟩).elim

theorem accepted (a : Spare B) (b : Compatible B) : Pass univ (net B) :=
  accept_local (local_of_spare a b)

end Rainbow.Ports
