import LeanVerify.Correctness
namespace LeanVerify
def merqle_kitInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (merqle_kitMint merqle_kitInit 2 (2 * merqle_kitUnitCostWei)).isSome = true := by decide
example : merqle_kitMint { merqle_kitInit with locked := 2 } 1 merqle_kitUnitCostWei = none := by decide
example : merqle_kitAcceptOwner merqle_kitInit 0 = none := by decide
end LeanVerify
