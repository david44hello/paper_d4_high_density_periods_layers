-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Cycle.Tree

/-! Verify each subtree by kernel reduction and assemble the root certificate. -/

@[expose] public section

namespace Layers.LongPair.Subdivision

theorem shard0_valid : checkTree 500000000 500000000 575000000 575000000 shard0 = true := by
  decide

theorem shard1_valid : checkTree 500000000 575000000 575000000 650000000 shard1 = true := by
  decide

theorem shard2_valid : checkTree 575000000 575000000 612500000 650000000 shard2 = true := by
  decide

theorem shard3_valid : checkTree 612500000 575000000 650000000 650000000 shard3 = true := by
  decide

theorem shard4_valid : checkTree 500000000 650000000 583333333 725000000 shard4 = true := by
  decide

theorem shard5_valid : checkTree 500000000 725000000 583333333 800000000 shard5 = true := by
  decide

theorem shard6_valid : checkTree 583333333 650000000 666666667 725000000 shard6 = true := by
  decide

theorem shard7_valid : checkTree 583333333 725000000 666666667 800000000 shard7 = true := by
  decide

theorem fullTree_valid :
    checkTree (M / 2) (M / 2) 666666667 800000000 fullTree = true := by
  dsimp only [fullTree, checkTree, M]
  norm_num [shard0_valid, shard1_valid, shard2_valid, shard3_valid,
    shard4_valid, shard5_valid, shard6_valid, shard7_valid]

end Layers.LongPair.Subdivision
