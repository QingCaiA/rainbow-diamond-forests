import Rainbow
import Lean
open Lean
set_option pp.funBinderTypes true
#print Rainbow.pairs
#print Rainbow.mass
#print Rainbow.Matches
#print Rainbow.Graph.Copy
#print Rainbow.Graph.Universal
#print Rainbow.Graph.Circuit
#print Rainbow.Graph.HasCycle
#print Rainbow.Graph.Oriented
#print Rainbow.Graph.Connected
#print Rainbow.scale
#print Rainbow.cubeScale
#print Rainbow.Gem.Marked
#print Rainbow.Gem.square
#print Rainbow.Ports.Matches
#print Rainbow.Ports.Top
#print Rainbow.Ports.Below
#print Rainbow.Ports.All
#print Rainbow.Ports.Inside
#print Rainbow.Ports.inner
#print Rainbow.Ports.Limits
#print Rainbow.Ports.Valid
#print Rainbow.Ports.Pass
#print Rainbow.Ports.Sparse
#print Rainbow.Ports.Full
#print Rainbow.Ports.Single
#print Rainbow.Ports.Down
#print Rainbow.Ports.Ranked
#print Rainbow.Ports.Split
#print Rainbow.Ports.Routes
#print Rainbow.Ports.Capacity
#print Rainbow.Ports.Point
#print Rainbow.Ports.Frame
#print Rainbow.Ports.diamond
#print Rainbow.Ports.join
#print Rainbow.Ports.net
#print Rainbow.Ports.Spare
#print Rainbow.Ports.Used
#print Rainbow.Ports.Compatible
#print Rainbow.Ports.track
#print Rainbow.Ports.gap
#print Rainbow.Ports.level
#print Rainbow.Ports.red
#print Rainbow.Ports.pair
#print Rainbow.Ports.Local
#print Rainbow.Ports.matching
#print Rainbow.Ports.marks
#print Rainbow.Ports.localPay
#print Rainbow.Ports.Test
#print Rainbow.Ports.Three
#print Rainbow.Ports.Quiet
#print Rainbow.Ports.Witness
#print Rainbow.Ports.cell
#print Rainbow.Ports.internal
#print Rainbow.Ports.piece
#print Rainbow.Ports.chosen
#print Rainbow.Ports.OnlyOne
#print Rainbow.Ports.Plan
#print Rainbow.Ports.BadOrder
#print Rainbow.Ports.Failure
#print Rainbow.Ports.fan
#print Rainbow.Ports.Fringe
#print Rainbow.Ports.add
#print Rainbow.Ports.Packets
#print Rainbow.Ports.Slots
#print Rainbow.Ports.Two
#check Rainbow.Ports.bill
#print axioms Rainbow.Ports.bill
#check Rainbow.Ports.Ranked.count
#print axioms Rainbow.Ports.Ranked.count
#check Rainbow.Ports.Ranked.acyclic
#print axioms Rainbow.Ports.Ranked.acyclic
#check Rainbow.Ports.Split.numbers
#print axioms Rainbow.Ports.Split.numbers
#check Rainbow.Ports.Split.sparse
#print axioms Rainbow.Ports.Split.sparse
#check Rainbow.Ports.Split.accept
#print axioms Rainbow.Ports.Split.accept
#check Rainbow.Gem.allocate
#print axioms Rainbow.Gem.allocate
#check Rainbow.Ports.reverse_order
#print axioms Rainbow.Ports.reverse_order
#check Rainbow.Ports.Split.slots
#print axioms Rainbow.Ports.Split.slots
#check Rainbow.Ports.stronger
#print axioms Rainbow.Ports.stronger
#check Rainbow.any_budget
#print axioms Rainbow.any_budget
#check Rainbow.Gem.exact_bill
#print axioms Rainbow.Gem.exact_bill
#check Rainbow.Gem.thin_split
#print axioms Rainbow.Gem.thin_split
#check Rainbow.Gem.sizes
#print axioms Rainbow.Gem.sizes
#check Rainbow.Gem.base_case
#print axioms Rainbow.Gem.base_case
#check Rainbow.Ports.join.flip
#print axioms Rainbow.Ports.join.flip
#check Rainbow.Ports.net.flip
#print axioms Rainbow.Ports.net.flip
#check Rainbow.Ports.net.loop
#print axioms Rainbow.Ports.net.loop
#check Rainbow.Ports.prior
#print axioms Rainbow.Ports.prior
#check Rainbow.Ports.side
#print axioms Rainbow.Ports.side
#check Rainbow.Ports.track_rank
#print axioms Rainbow.Ports.track_rank
#check Rainbow.Ports.select
#print axioms Rainbow.Ports.select
#check Rainbow.Ports.table
#print axioms Rainbow.Ports.table
#check Rainbow.Ports.cut
#print axioms Rainbow.Ports.cut
#check Rainbow.Ports.local_of_spare
#print axioms Rainbow.Ports.local_of_spare
#check Rainbow.Ports.accept_local
#print axioms Rainbow.Ports.accept_local
#check Rainbow.Ports.accepted
#print axioms Rainbow.Ports.accepted
#check Rainbow.Book.simple
#print axioms Rainbow.Book.simple
#check Rainbow.Book.diamond_graph
#print axioms Rainbow.Book.diamond_graph
#check Rainbow.Book.from_pack
#print axioms Rainbow.Book.from_pack
#check Rainbow.Book.to_page
#print axioms Rainbow.Book.to_page
#check Rainbow.Book.page_ring
#print axioms Rainbow.Book.page_ring
#check Rainbow.scale_large
#print axioms Rainbow.scale_large
#check Rainbow.budget_of_divisors
#print axioms Rainbow.budget_of_divisors
#check Rainbow.eventual_budget
#print axioms Rainbow.eventual_budget
#check Rainbow.square_budget
#print axioms Rainbow.square_budget
#check Rainbow.strong_budget
#print axioms Rainbow.strong_budget
#check Rainbow.Ports.sparse
#print axioms Rainbow.Ports.sparse
#check Rainbow.Ports.Full.pos
#print axioms Rainbow.Ports.Full.pos
#check Rainbow.Ports.Full.tight
#print axioms Rainbow.Ports.Full.tight
#check Rainbow.Ports.Inside.mono
#print axioms Rainbow.Ports.Inside.mono
#check Rainbow.Ports.bridge
#print axioms Rainbow.Ports.bridge
#check Rainbow.Book.mass_eq
#print axioms Rainbow.Book.mass_eq
#check Rainbow.Book.twice_forward
#print axioms Rainbow.Book.twice_forward
#check Rainbow.Book.internal
#print axioms Rainbow.Book.internal
#check Rainbow.Book.total_price
#print axioms Rainbow.Book.total_price
#check Rainbow.Book.price_cap
#print axioms Rainbow.Book.price_cap
#check Rainbow.Book.star_price
#print axioms Rainbow.Book.star_price
#check Rainbow.Ports.Quiet.test
#print axioms Rainbow.Ports.Quiet.test
#check Rainbow.Ports.Witness.passes
#print axioms Rainbow.Ports.Witness.passes
#check Rainbow.Ports.witness
#print axioms Rainbow.Ports.witness
#check Rainbow.Ports.three
#print axioms Rainbow.Ports.three
#check Rainbow.Ports.triangle
#print axioms Rainbow.Ports.triangle
#check Rainbow.mem_pairs
#print axioms Rainbow.mem_pairs
#check Rainbow.mem_nbr
#print axioms Rainbow.mem_nbr
#check Rainbow.mass_mono
#print axioms Rainbow.mass_mono
#check Rainbow.Caps.sub
#print axioms Rainbow.Caps.sub
#check Rainbow.mass_sum
#print axioms Rainbow.mass_sum
#check Rainbow.mass_le
#print axioms Rainbow.mass_le
#check Rainbow.mass_bound
#print axioms Rainbow.mass_bound
#check Rainbow.mass_rows
#print axioms Rainbow.mass_rows
#check Rainbow.across
#print axioms Rainbow.across
#check Rainbow.degree_bound
#print axioms Rainbow.degree_bound
#check Rainbow.mass_drop
#print axioms Rainbow.mass_drop
#check Rainbow.remove_loss
#print axioms Rainbow.remove_loss
#check Rainbow.Ports.Split.two
#print axioms Rainbow.Ports.Split.two
#check Rainbow.Ports.exact_two
#print axioms Rainbow.Ports.exact_two
#check Rainbow.Ports.attached_two
#print axioms Rainbow.Ports.attached_two
#check Rainbow.charge
#print axioms Rainbow.charge
#check Rainbow.square_delete
#print axioms Rainbow.square_delete
#check Rainbow.forbidden_clean
#print axioms Rainbow.forbidden_clean
#check Rainbow.find_red
#print axioms Rainbow.find_red
#check Rainbow.cycle_delete
#print axioms Rainbow.cycle_delete
#check Rainbow.layer_nested
#print axioms Rainbow.layer_nested
#check Rainbow.layer_sub
#print axioms Rainbow.layer_sub
#check Rainbow.layer_next
#print axioms Rainbow.layer_next
#check Rainbow.place_forest
#print axioms Rainbow.place_forest
#check Rainbow.layer_mass
#print axioms Rainbow.layer_mass
#check Rainbow.layer_supply
#print axioms Rainbow.layer_supply
#check Rainbow.embed_pseudoforest
#print axioms Rainbow.embed_pseudoforest
#check Rainbow.ring_next
#print axioms Rainbow.ring_next
#check Rainbow.Rings.info
#print axioms Rainbow.Rings.info
#check Rainbow.ForestOver.info
#print axioms Rainbow.ForestOver.info
#check Rainbow.ForestOver.mono
#print axioms Rainbow.ForestOver.mono
#check Rainbow.one_ring
#print axioms Rainbow.one_ring
#check Rainbow.Graph.degree_two
#print axioms Rainbow.Graph.degree_two
#check Rainbow.Graph.find_cycle
#print axioms Rainbow.Graph.find_cycle
#check Rainbow.Graph.Circuit.sub
#print axioms Rainbow.Graph.Circuit.sub
#check Rainbow.Graph.Circuit.arc
#print axioms Rainbow.Graph.Circuit.arc
#check Rainbow.Graph.Circuit.two
#print axioms Rainbow.Graph.Circuit.two
#check Rainbow.Graph.Circuit.neighbors
#print axioms Rainbow.Graph.Circuit.neighbors
#check Rainbow.Graph.Circuit.exhaust
#print axioms Rainbow.Graph.Circuit.exhaust
#check Rainbow.Graph.Circuit.avoid
#print axioms Rainbow.Graph.Circuit.avoid
#check Rainbow.Graph.orient_regular
#print axioms Rainbow.Graph.orient_regular
#check Rainbow.Graph.orient
#print axioms Rainbow.Graph.orient
#check Rainbow.Graph.oriented
#print axioms Rainbow.Graph.oriented
#check Rainbow.cyclic_copy_ring
#print axioms Rainbow.cyclic_copy_ring
#check Rainbow.RingSupply.spare
#print axioms Rainbow.RingSupply.spare
#check Rainbow.tint_eq
#print axioms Rainbow.tint_eq
#check Rainbow.place_rings
#print axioms Rainbow.place_rings
#check Rainbow.Book.exact_host
#print axioms Rainbow.Book.exact_host
#check Rainbow.Book.rename
#print axioms Rainbow.Book.rename
#check Rainbow.Book.base_host
#print axioms Rainbow.Book.base_host
#check Rainbow.Gem.any_larger
#print axioms Rainbow.Gem.any_larger
#check Rainbow.book_budget
#print axioms Rainbow.book_budget
#check Rainbow.square_bound
#print axioms Rainbow.square_bound
#check Rainbow.square
#print axioms Rainbow.square
#check Rainbow.cycle_bound
#print axioms Rainbow.cycle_bound
#check Rainbow.bound_mono
#print axioms Rainbow.bound_mono
#check Rainbow.protected_ring
#print axioms Rainbow.protected_ring
#check Rainbow.force
#print axioms Rainbow.force
#check Rainbow.Gem.few_light
#print axioms Rainbow.Gem.few_light
#check Rainbow.Gem.small_row
#print axioms Rainbow.Gem.small_row
#check Rainbow.Gem.bright_size
#print axioms Rainbow.Gem.bright_size
#check Rainbow.Gem.layers
#print axioms Rainbow.Gem.layers
#check Rainbow.Gem.gem_bound
#print axioms Rainbow.Gem.gem_bound
#check Rainbow.Gem.gem_witness
#print axioms Rainbow.Gem.gem_witness
#check Rainbow.Graph.copy_iff
#print axioms Rainbow.Graph.copy_iff
#check Rainbow.Graph.universal_iff
#print axioms Rainbow.Graph.universal_iff
#check Rainbow.Graph.threshold
#print axioms Rainbow.Graph.threshold
#check Rainbow.Graph.edge_insert
#print axioms Rainbow.Graph.edge_insert
#check Rainbow.Graph.connected_sparse
#print axioms Rainbow.Graph.connected_sparse
#check Rainbow.Graph.dense_cycle
#print axioms Rainbow.Graph.dense_cycle
#check Rainbow.Graph.unicyclic_threshold
#print axioms Rainbow.Graph.unicyclic_threshold
#check Rainbow.Gem.inside_cap
#print axioms Rainbow.Gem.inside_cap
#check Rainbow.Gem.outside_cap
#print axioms Rainbow.Gem.outside_cap
#check Rainbow.Gem.right_sym
#print axioms Rainbow.Gem.right_sym
#check Rainbow.Gem.sum_outside
#print axioms Rainbow.Gem.sum_outside
#check Rainbow.Gem.sum_inside
#print axioms Rainbow.Gem.sum_inside
#check Rainbow.Gem.right_mass
#print axioms Rainbow.Gem.right_mass
#check Rainbow.Gem.group_total
#print axioms Rainbow.Gem.group_total
#check Rainbow.Ports.raise_rank
#print axioms Rainbow.Ports.raise_rank
#check Rainbow.Ports.extend
#print axioms Rainbow.Ports.extend
#check Rainbow.Ports.pull_test
#print axioms Rainbow.Ports.pull_test
#check Rainbow.Ports.extend_cycle
#print axioms Rainbow.Ports.extend_cycle
#check Rainbow.Ports.grow
#print axioms Rainbow.Ports.grow
#check Rainbow.Ports.decorated
#print axioms Rainbow.Ports.decorated
#check Rainbow.harmonic
#print axioms Rainbow.harmonic
#check Rainbow.Gem.seven
#print axioms Rainbow.Gem.seven
#check Rainbow.Gem.fresh
#print axioms Rainbow.Gem.fresh
#check Rainbow.Gem.join_colour
#print axioms Rainbow.Gem.join_colour
#check Rainbow.Gem.compare_spines
#print axioms Rainbow.Gem.compare_spines
#check Rainbow.Gem.relaxed
#print axioms Rainbow.Gem.relaxed
#check Rainbow.Gem.host_size
#print axioms Rainbow.Gem.host_size
#check Rainbow.Gem.universal_marked
#print axioms Rainbow.Gem.universal_marked
#check Rainbow.Gem.symmetric
#print axioms Rainbow.Gem.symmetric
#check Rainbow.Gem.mixed_cost
#print axioms Rainbow.Gem.mixed_cost
#check Rainbow.Gem.bill_add
#print axioms Rainbow.Gem.bill_add
#check Rainbow.Gem.split_mass
#print axioms Rainbow.Gem.split_mass
#check Rainbow.Gem.bill_sum
#print axioms Rainbow.Gem.bill_sum
#check Rainbow.Gem.ledger
#print axioms Rainbow.Gem.ledger
#check Rainbow.Gem.count_filter_map
#print axioms Rainbow.Gem.count_filter_map
#check Rainbow.Gem.marked_map
#print axioms Rainbow.Gem.marked_map
#check Rainbow.Gem.marked_grow
#print axioms Rainbow.Gem.marked_grow
#check Rainbow.Gem.marked_paint
#print axioms Rainbow.Gem.marked_paint
#check Rainbow.Book.layers
#print axioms Rainbow.Book.layers
#check Rainbow.Gem.short_lists
#print axioms Rainbow.Gem.short_lists
#check Rainbow.Gem.unlisted
#print axioms Rainbow.Gem.unlisted
#check Rainbow.Ports.simultaneous
#print axioms Rainbow.Ports.simultaneous
#check Rainbow.Ports.bound
#print axioms Rainbow.Ports.bound
#check Rainbow.Ports.below
#print axioms Rainbow.Ports.below
#check Rainbow.Ports.exclusive
#print axioms Rainbow.Ports.exclusive
#check Rainbow.Ports.necessary
#print axioms Rainbow.Ports.necessary
#check Rainbow.Book.extend
#print axioms Rainbow.Book.extend
#check Rainbow.Book.transversal
#print axioms Rainbow.Book.transversal
#check Rainbow.Book.spine_cover
#print axioms Rainbow.Book.spine_cover
#check Rainbow.Book.crossing
#print axioms Rainbow.Book.crossing
#check Rainbow.Book.paint_mass
#print axioms Rainbow.Book.paint_mass
#check Rainbow.Book.paired
#print axioms Rainbow.Book.paired
#check Rainbow.Book.parameters
#print axioms Rainbow.Book.parameters
#check Rainbow.Ports.charge_paths
#print axioms Rainbow.Ports.charge_paths
#check Rainbow.Ports.Split.paths
#print axioms Rainbow.Ports.Split.paths
#check Rainbow.Ports.Split.capacity
#print axioms Rainbow.Ports.Split.capacity
#check Rainbow.Book.pay
#print axioms Rainbow.Book.pay
#check Rainbow.Book.row_ok
#print axioms Rainbow.Book.row_ok
#check Rainbow.Book.collect
#print axioms Rainbow.Book.collect
#check Rainbow.low
#print axioms Rainbow.low
#check Rainbow.core_loss
#print axioms Rainbow.core_loss
#check Rainbow.peel
#print axioms Rainbow.peel
#check Rainbow.cubeScale_pow
#print axioms Rainbow.cubeScale_pow
#check Rainbow.grow_ratio
#print axioms Rainbow.grow_ratio
#check Rainbow.Ports.pull
#print axioms Rainbow.Ports.pull
#check Rainbow.Realization.glue_sym
#print axioms Rainbow.Realization.glue_sym
#check Rainbow.Realization.glue_mass
#print axioms Rainbow.Realization.glue_mass
#check Rainbow.Realization.glue_cycle
#print axioms Rainbow.Realization.glue_cycle
#check Rainbow.Realization.on_set
#print axioms Rainbow.Realization.on_set
#check Rainbow.realize
#print axioms Rainbow.realize
#check Rainbow.Rectangle.mem_live
#print axioms Rainbow.Rectangle.mem_live
#check Rainbow.Rectangle.total_live
#print axioms Rainbow.Rectangle.total_live
#check Rainbow.Rectangle.debit
#print axioms Rainbow.Rectangle.debit
#check Rainbow.Rectangle.fill
#print axioms Rainbow.Rectangle.fill
#check Rainbow.Gem.reserve
#print axioms Rainbow.Gem.reserve
#check Rainbow.deep_sub
#print axioms Rainbow.deep_sub
#check Rainbow.deep_loss
#print axioms Rainbow.deep_loss
#check Rainbow.step_out
#print axioms Rainbow.step_out
#check Rainbow.return_path
#print axioms Rainbow.return_path
#check Rainbow.seed
#print axioms Rainbow.seed
#check Rainbow.return_forced
#print axioms Rainbow.return_forced
#check Rainbow.square_low
#print axioms Rainbow.square_low
#check Rainbow.Ports.tri_hit
#print axioms Rainbow.Ports.tri_hit
#check Rainbow.Ports.plan_of_test
#print axioms Rainbow.Ports.plan_of_test
#check Rainbow.Ports.test_of_plan
#print axioms Rainbow.Ports.test_of_plan
#check Rainbow.Ports.tests
#print axioms Rainbow.Ports.tests
#check Rainbow.Ports.gem_fails
#print axioms Rainbow.Ports.gem_fails
#check Rainbow.Ports.sharp
#print axioms Rainbow.Ports.sharp
#check Rainbow.Book.Touch.flip
#print axioms Rainbow.Book.Touch.flip
#check Rainbow.Book.no_three
#print axioms Rainbow.Book.no_three
#check Rainbow.Book.paint_sym
#print axioms Rainbow.Book.paint_sym
#check Rainbow.Book.protected_paint
#print axioms Rainbow.Book.protected_paint
#check Rainbow.witness
#print axioms Rainbow.witness
#check Rainbow.square_witness
#print axioms Rainbow.square_witness
#check Rainbow.simultaneous
#print axioms Rainbow.simultaneous
#check Rainbow.Gem.v_small
#print axioms Rainbow.Gem.v_small
#check Rainbow.Gem.v_bound
#print axioms Rainbow.Gem.v_bound
#check Rainbow.Gem.slots
#print axioms Rainbow.Gem.slots
#check Rainbow.Gem.thin_map
#print axioms Rainbow.Gem.thin_map
#check Rainbow.Gem.thin_grow
#print axioms Rainbow.Gem.thin_grow
#check Rainbow.Gem.available
#print axioms Rainbow.Gem.available
#check Rainbow.Gem.groups
#print axioms Rainbow.Gem.groups
#check Rainbow.Gem.thin_paint
#print axioms Rainbow.Gem.thin_paint
#check Rainbow.Gem.edge_bound
#print axioms Rainbow.Gem.edge_bound
#check Rainbow.Book.count_same
#print axioms Rainbow.Book.count_same
#check Rainbow.Book.row_palette
#print axioms Rainbow.Book.row_palette
#check Rainbow.Book.few_light
#print axioms Rainbow.Book.few_light
#check Rainbow.Book.small_row
#print axioms Rainbow.Book.small_row
#check Rainbow.Book.mem_sel
#print axioms Rainbow.Book.mem_sel
#check Rainbow.Book.all_count
#print axioms Rainbow.Book.all_count
#check Rainbow.Book.smaller
#print axioms Rainbow.Book.smaller
#check Rainbow.Book.split_count
#print axioms Rainbow.Book.split_count
#check Rainbow.Book.swap_count
#print axioms Rainbow.Book.swap_count
#check Rainbow.Book.times
#print axioms Rainbow.Book.times
#check Rainbow.Book.below
#print axioms Rainbow.Book.below
#check Rainbow.Book.by_label
#print axioms Rainbow.Book.by_label
#check Rainbow.Book.freq_sum
#print axioms Rainbow.Book.freq_sum
#check Rainbow.Book.mem_pop
#print axioms Rainbow.Book.mem_pop
#check Rainbow.Book.pop_bound
#print axioms Rainbow.Book.pop_bound
#check Rainbow.Book.total_rows
#print axioms Rainbow.Book.total_rows
#check Rainbow.Book.both
#print axioms Rainbow.Book.both
#check Rainbow.Sparse.used
#print axioms Rainbow.Sparse.used
#check Rainbow.Sparse.room
#print axioms Rainbow.Sparse.room
#check Rainbow.fresh
#print axioms Rainbow.fresh
#check Rainbow.next_trail
#print axioms Rainbow.next_trail
#check Rainbow.Sparse.path
#print axioms Rainbow.Sparse.path
#check Rainbow.collision
#print axioms Rainbow.collision
#check Rainbow.Sparse.cycle
#print axioms Rainbow.Sparse.cycle
#check Rainbow.big_star
#print axioms Rainbow.big_star
#check Rainbow.Ports.rejected
#print axioms Rainbow.Ports.rejected
#check Rainbow.Ports.classify
#print axioms Rainbow.Ports.classify
#check Rainbow.Ports.fan_spare
#print axioms Rainbow.Ports.fan_spare
#check Rainbow.Ports.fan_conflict
#print axioms Rainbow.Ports.fan_conflict
#check Rainbow.Ports.fan_connected
#print axioms Rainbow.Ports.fan_connected
#check Rainbow.Ports.infinite_family
#print axioms Rainbow.Ports.infinite_family
#check Rainbow.Ports.twelve
#print axioms Rainbow.Ports.twelve
#check Rainbow.RingIn.copy
#print axioms Rainbow.RingIn.copy
#check Rainbow.family_budget
#print axioms Rainbow.family_budget
#check Rainbow.pseudoforest_divisor
#print axioms Rainbow.pseudoforest_divisor
#check Rainbow.pseudoforest_lower
#print axioms Rainbow.pseudoforest_lower
#check Rainbow.square_lower
#print axioms Rainbow.square_lower
#check Rainbow.cyclic_upper
#print axioms Rainbow.cyclic_upper
#check Rainbow.pseudoforest_threshold
#print axioms Rainbow.pseudoforest_threshold
#check Rainbow.cycle_threshold
#print axioms Rainbow.cycle_threshold
#check Rainbow.square_threshold
#print axioms Rainbow.square_threshold
#check Rainbow.Ports.mem_cell
#print axioms Rainbow.Ports.mem_cell
#check Rainbow.Ports.cell_full
#print axioms Rainbow.Ports.cell_full
#check Rainbow.Ports.forced
#print axioms Rainbow.Ports.forced
#check Rainbow.Ports.demanded
#print axioms Rainbow.Ports.demanded
#check Rainbow.Ports.required
#print axioms Rainbow.Ports.required
#check Rainbow.Ports.exact_test
#print axioms Rainbow.Ports.exact_test
#check Rainbow.Ports.criterion
#print axioms Rainbow.Ports.criterion
#check Rainbow.Book.bright_size
#print axioms Rainbow.Book.bright_size
#check Rainbow.Book.cap_many
#print axioms Rainbow.Book.cap_many
#check Rainbow.Book.star_fiber
#print axioms Rainbow.Book.star_fiber
#check Rainbow.Book.short_lists
#print axioms Rainbow.Book.short_lists
#check Rainbow.Book.unlisted
#print axioms Rainbow.Book.unlisted
#check Rainbow.mem_vert
#print axioms Rainbow.mem_vert
#check Rainbow.mem_link
#print axioms Rainbow.mem_link
#check Rainbow.verts_le
#print axioms Rainbow.verts_le
#check Rainbow.links_le
#print axioms Rainbow.links_le
#check Rainbow.Trail.start
#print axioms Rainbow.Trail.start
#check Rainbow.snoc_old
#print axioms Rainbow.snoc_old
#check Rainbow.snoc_last
#print axioms Rainbow.snoc_last
#check Rainbow.add_inj
#print axioms Rainbow.add_inj
#check Rainbow.Trail.diff_snoc
#print axioms Rainbow.Trail.diff_snoc
#check Rainbow.Trail.step
#print axioms Rainbow.Trail.step
#check Rainbow.Trail.close
#print axioms Rainbow.Trail.close
#check Rainbow.verts_snoc
#print axioms Rainbow.verts_snoc
#check Rainbow.links_snoc
#print axioms Rainbow.links_snoc
#check Rainbow.Trail.clean
#print axioms Rainbow.Trail.clean
#check Rainbow.RingIn.mono
#print axioms Rainbow.RingIn.mono
#check Rainbow.Book.not_small
#print axioms Rainbow.Book.not_small
#check Rainbow.Book.three_choices
#print axioms Rainbow.Book.three_choices
#check Rainbow.Book.transfer
#print axioms Rainbow.Book.transfer
#check Rainbow.Cuts.parameters
#print axioms Rainbow.Cuts.parameters
#check Rainbow.upper
#print axioms Rainbow.upper
#check Rainbow.Cuts.refund
#print axioms Rainbow.Cuts.refund
#check Rainbow.Cuts.spent
#print axioms Rainbow.Cuts.spent
#check Rainbow.Cuts.afford
#print axioms Rainbow.Cuts.afford
#check Rainbow.Cuts.splitCut
#print axioms Rainbow.Cuts.splitCut
#check Rainbow.Cuts.star
#print axioms Rainbow.Cuts.star
#check Rainbow.Cuts.pull
#print axioms Rainbow.Cuts.pull
#check Rainbow.Cuts.pullMany
#print axioms Rainbow.Cuts.pullMany
#check Rainbow.Cuts.base
#print axioms Rainbow.Cuts.base
#check Rainbow.Cuts.emptyReady
#print axioms Rainbow.Cuts.emptyReady
#check Rainbow.Cuts.manyZero
#print axioms Rainbow.Cuts.manyZero
#check Rainbow.Cuts.manyOne
#print axioms Rainbow.Cuts.manyOne
#check Rainbow.Cuts.stepEdges
#print axioms Rainbow.Cuts.stepEdges
#check Rainbow.Cuts.twice
#print axioms Rainbow.Cuts.twice
#check Rainbow.Cuts.cross
#print axioms Rainbow.Cuts.cross
#check Rainbow.Cuts.least
#print axioms Rainbow.Cuts.least
#check Rainbow.Cuts.clusters
#print axioms Rainbow.Cuts.clusters
#check Rainbow.Cuts.stars
#print axioms Rainbow.Cuts.stars
#check Rainbow.Cuts.grow
#print axioms Rainbow.Cuts.grow
#check Rainbow.Cuts.mass_le
#print axioms Rainbow.Cuts.mass_le
#check Rainbow.Cuts.total_le
#print axioms Rainbow.Cuts.total_le
#check Rainbow.Cuts.mass_spend
#print axioms Rainbow.Cuts.mass_spend
#check Rainbow.Cuts.stillLarge
#print axioms Rainbow.Cuts.stillLarge
#check Rainbow.Cuts.trim
#print axioms Rainbow.Cuts.trim
#check Rainbow.Cuts.reserve
#print axioms Rainbow.Cuts.reserve
#check Rainbow.Cuts.exactOrder
#print axioms Rainbow.Cuts.exactOrder
#check Rainbow.Cuts.extend
#print axioms Rainbow.Cuts.extend
#check Rainbow.Cuts.save
#print axioms Rainbow.Cuts.save
#check Rainbow.Cuts.progress
#print axioms Rainbow.Cuts.progress
#check Rainbow.Cuts.splitSize
#print axioms Rainbow.Cuts.splitSize

run_cmd do
  let env ← getEnv
  let mut decls : Std.HashSet Name := {}
  for moduleName in env.header.moduleNames, info in env.header.moduleData do
    if (`Rainbow).isPrefixOf moduleName then
      for id in info.constNames do decls := decls.insert id
  if decls.isEmpty then throwError "Empty library"
  let action : CollectAxioms.M Unit := decls.toArray.forM CollectAxioms.collect
  let (_, state) := (action.run env).run {}
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unapproved axiom {ax}"
  logInfo m!"PASS transitive axiom audit for {decls.size} declarations, union {state.axioms}"
