import LeanVerify.Invariants
namespace LeanVerify
theorem merqle_kit_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : merqle_kitMint st amt val = none := by
  simp [merqle_kitMint, hLock]

theorem merqle_kit_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * merqle_kitUnitCostWei) : merqle_kitMint st amt val = none := by
  unfold merqle_kitMint
  simp [Nat.not_le_of_lt hUnder]

theorem merqle_kit_zero_owner_rejected (st : ContractState) :
    merqle_kitAcceptOwner st 0 = none := by
  simp [merqle_kitAcceptOwner]
end LeanVerify
