import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.AbsoluteZeros
import Hilbert16.Blueprint.Matching.ContextSources
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalCallFlagInput
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
/-!
# Layer large-clock calls on a flag chart

A one-rate layer generator has one large clock. That clock is an affine
combination of flag scales with a bounded ordinary remainder. The second
model clock is identically zero, so its flag expression is the zero
ordinary input. Erasing the clock keeps the endpoint layers, the state,
and the ordinary parameters. The flag arguments are the call's own reading.
Source: 07-regular.tex:16–22,29–40; 11-counting.tex:840–854.
-/

noncomputable section

namespace Hilbert16.RawPacketCovers

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- A layer call whose primary clock is one flag combination, and whose
reading lands in the kernel domain, is a primitive flag input. -/
def layer_large_clock_call_input {D m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : PrimitiveCall D) (C : RealFlagCoordinates F n b)
    (map : Space (n + k) → Space D)
    (S : LayerSpec) (cert : LayerCertificate P.primitive.kernel S)
    (hmodel : P.primitive.model = .layer S cert)
    (prim : PrimaryCombination C)
    (hAnalytic : AnalyticOnNhd ℝ (fun x => P.arguments (map x)) C.domain)
    (admitted : ∀ x ∈ C.domain, P.arguments (map x) ∈ P.primitive.kernel.domain)
    (hclock0 : ∀ x ∈ C.domain,
      (PrimitiveCertificate.layer S cert).clock 0 (P.arguments (map x)) = prim.eval x)
    (hdiv : Tendsto (fun q => prim.eval (C.reference q)) atTop atTop)
    (bounded : Space n → Space P.argumentCount)
    (bounded_analytic : AnalyticOnNhd ℝ bounded C.ordinaryDomain)
    (bounded_identity : ∀ x ∈ C.domain,
      (PrimitiveCertificate.layer S cert).withoutClocks (P.arguments (map x)) =
        bounded (fun j => x (Fin.castAdd k j))) :
    TerminalCallFlagInput P C map := by
  let zeroOrd : BoundedOrdinaryInput C.ordinaryDomain := {
    value := fun _ => (0 : ℝ)
    analytic := analyticOnNhd_const
    bound := 1
    bound_positive := zero_lt_one
    bounded := fun _ _ => abs_zero.trans_le zero_le_one
  }
  let arguments : Space (n + k) → Space P.argumentCount := fun x => P.arguments (map x)
  let primary : Fin 1 → PrimaryCombination C := fun _ => prim
  let clockExpression : Fin 2 → ClockExpression C 1 primary :=
    fun j => if j = 0 then .primary 0 else .ordinary zeroOrd
  have hEval0 : ∀ x, (clockExpression 0).eval x = prim.eval x := by
    intro x
    rw [show clockExpression 0 = .primary (0 : Fin 1) from ite_eq_left rfl]
    rfl
  have hEval1 : ∀ x, (clockExpression 1).eval x = 0 := by
    intro x
    rw [show clockExpression 1 = .ordinary zeroOrd from
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    rfl
  have hClock1 : ∀ y, (PrimitiveCertificate.layer S cert).clock 1 y = 0 := by
    intro y
    unfold PrimitiveCertificate.clock
    dsimp
  have hPrim : (clockExpression 0).IsPrimary := by
    rw [show clockExpression 0 = .primary (0 : Fin 1) from ite_eq_left rfl]
    exact trivial
  have href : ∀ q, C.reference q ∈ C.domain := by
    intro q
    simpa [RealFlagCoordinates.domain] using
      And.intro (C.reference_ordinary q) (C.reference_free q)
  have flagMap_arguments_cast {model model' : PrimitiveCertificate P.primitive.kernel}
      (h : model = model') (A : PrimitiveFlagMap model C) :
      (h ▸ A).arguments = A.arguments := by
    subst h
    rfl
  let flagLayer : PrimitiveFlagMap (.layer S cert) C := {
    primaryCount := 1
    primary := primary
    arguments := arguments
    arguments_analytic := hAnalytic
    admitted := admitted
    clockExpression := clockExpression
    clock_identity := by
      intro x hx j
      refine Fin.cases ?_ ?_ j
      · rw [hEval0]
        exact hclock0 x hx
      · intro i
        have hi : i = 0 := Subsingleton.elim i 0
        have hone : (1 : Fin 2) = Fin.succ (0 : Fin 1) := by decide
        rw [hi, ← hone, hEval1, hClock1]
    boundedArguments := bounded
    bounded_analytic := bounded_analytic
    bounded_identity := bounded_identity
    large_clock_regime := by
      refine ⟨hPrim, ?_⟩
      exact (tendsto_congr (fun q => hclock0 (C.reference q) (href q))).mpr hdiv
  }
  refine TerminalCallFlagInput.primitive (hmodel.symm ▸ flagLayer) ?_
  intro x hx
  rw [flagMap_arguments_cast hmodel.symm flagLayer]

#print axioms layer_large_clock_call_input

end Hilbert16.RawPacketCovers
