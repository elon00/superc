import LeanVerify.Transitions
namespace LeanVerify
def supercSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= supercMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
