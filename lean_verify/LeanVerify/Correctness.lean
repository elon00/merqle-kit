import LeanVerify.Security
namespace LeanVerify
theorem merqle_kit_mint_preserves_cap (st st' : ContractState) (amt val : Nat)
    (hOk : merqle_kitMint st amt val = some st') :
    st'.totalSupply <= merqle_kitMaxCap ∧ st'.totalSupply = st.totalSupply + amt := by
  unfold merqle_kitMint at hOk
  repeat (split at hOk; try contradiction)
  rename_i hL hA hV hCap
  injection hOk with hEq
  subst hEq
  dsimp only
  omega

theorem merqle_kit_mint_conserves_supply_diff (st st' : ContractState) (amt val : Nat)
    (hInv : st.senderBalance <= st.totalSupply)
    (hOk : merqle_kitMint st amt val = some st') :
    st'.senderBalance <= st'.totalSupply := by
  unfold merqle_kitMint at hOk
  repeat (split at hOk; try contradiction)
  injection hOk with hEq
  subst hEq
  dsimp only
  omega
end LeanVerify
