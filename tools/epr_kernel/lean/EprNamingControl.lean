import EprNamingCall

open Aeneas Aeneas.Std
namespace FangEprNamingGenerator

theorem branch_ok_value {T E : Type _} (value : T) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok value : core.result.Result T E) =
      .ok (.Continue value) := by
  rfl

theorem branch_err_value {T E : Type _} (error : E) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Err error : core.result.Result T E) =
      .ok (.Break (.Err error)) := by
  rfl

#print axioms branch_ok_value
#print axioms branch_err_value

end FangEprNamingGenerator
