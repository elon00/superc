import LeanVerify.Invariants
namespace LeanVerify
theorem superc_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : supercMint st amt val = none := by
  simp [supercMint, hLock]

theorem superc_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * supercUnitCostWei) : supercMint st amt val = none := by
  unfold supercMint
  simp [Nat.not_le_of_lt hUnder]

theorem superc_zero_owner_rejected (st : ContractState) :
    supercAcceptOwner st 0 = none := by
  simp [supercAcceptOwner]
end LeanVerify
