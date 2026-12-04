import LeanVerify.Correctness
namespace LeanVerify
def supercInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (supercMint supercInit 2 (2 * supercUnitCostWei)).isSome = true := by decide
example : supercMint { supercInit with locked := 2 } 1 supercUnitCostWei = none := by decide
example : supercAcceptOwner supercInit 0 = none := by decide
end LeanVerify
