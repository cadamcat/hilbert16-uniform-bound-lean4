import Hilbert16.Separation.CoupledRegions
/-!
Lower collar endpoints belong to the coupled domain but are excluded by
the strict selected interiors and strict collars. The endpoint assertion
uses only the named geometric definitions and their entering-boundary identity.
-/

open Set Hilbert16.Blueprint

namespace Hilbert16.Separation

/-- The entering-boundary identity and room ordering strictly order all
lower boundary heights on the common forward ray. -/
theorem lower_height_strictMono {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) (sign : Bool) {u : ℝ} (hu : geometry.commonStart < u) :
    StrictMono (fun j => (geometry.room sign j).lower u) := by
  cases m with
  | zero => exact fun j => Fin.elim0 j
  | succ m =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    have hstart : (geometry.room sign j.castSucc).start < u := by
      rwa [geometry.common_start]
    have horder := ((geometry.room sign j.castSucc).ordered u hstart).1
    have hwidth := inner_collarWidth_eq geometry sign j.castSucc (Nat.succ_lt_succ j.isLt) hu
    change (geometry.room sign j.castSucc).collarWidth u =
      (geometry.room sign j.castSucc).good u - (geometry.room sign j.succ).lower u at hwidth
    linarith

end Hilbert16.Separation
