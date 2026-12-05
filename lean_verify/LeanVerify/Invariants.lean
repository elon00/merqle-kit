import LeanVerify.Transitions
namespace LeanVerify
def merqle_kitSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= merqle_kitMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
