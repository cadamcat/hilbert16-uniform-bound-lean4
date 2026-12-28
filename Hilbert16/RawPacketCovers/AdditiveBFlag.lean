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
# Additive endpoint-layer calls on a flag chart

An additive generator with endpoint layers has two clocks. The outer clock
is an affine combination of flag scales with a bounded ordinary remainder,
and it grows faster than the inner clock. The inner clock is either another
such combination tending to `+∞`, or a bounded ordinary input tending to a
finite limit greater than `1`. Erasing the clocks keeps the logarithmic
correction, the slow amplitudes, both endpoint layers, the state, and the
ordinary parameters. The flag arguments are the call's own reading.
Source: 06-additive.tex:28–33,62–79,81–103; 11-counting.tex:840–854.
-/

noncomputable section

namespace Hilbert16.RawPacketCovers

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- An additive endpoint-layer call whose two clocks are flag combinations,
with the inner clock large and the outer clock growing faster, is a
primitive flag input. -/
def additive_b_large_clock_call_input {D m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : PrimitiveCall D) (C : RealFlagCoordinates F n b)
    (map : Space (n + k) → Space D)
    (S : AdditiveBSpec) (cert : AdditiveBCertificate P.primitive.kernel S)
    (hmodel : P.primitive.model = .additiveB S cert)
    (qClock QClock : PrimaryCombination C)
    (hAnalytic : AnalyticOnNhd ℝ (fun x => P.arguments (map x)) C.domain)
    (admitted : ∀ x ∈ C.domain, P.arguments (map x) ∈ P.primitive.kernel.domain)
    (hclock0 : ∀ x ∈ C.domain,
      (PrimitiveCertificate.additiveB S cert).clock 0 (P.arguments (map x)) = qClock.eval x)
    (hclock1 : ∀ x ∈ C.domain,
      (PrimitiveCertificate.additiveB S cert).clock 1 (P.arguments (map x)) = QClock.eval x)
    (hqDiv : Tendsto (fun t => qClock.eval (C.reference t)) atTop atTop)
    (hRatio : Tendsto (fun t =>
      QClock.eval (C.reference t) / qClock.eval (C.reference t)) atTop atTop)
    (bounded : Space n → Space P.argumentCount)
    (bounded_analytic : AnalyticOnNhd ℝ bounded C.ordinaryDomain)
    (bounded_identity : ∀ x ∈ C.domain,
      (PrimitiveCertificate.additiveB S cert).withoutClocks (P.arguments (map x)) =
        bounded (fun j => x (Fin.castAdd k j))) :
    TerminalCallFlagInput P C map := by
  let arguments : Space (n + k) → Space P.argumentCount := fun x => P.arguments (map x)
  let primary : Fin 2 → PrimaryCombination C :=
    fun j => if j = 0 then qClock else QClock
  let clockExpression : Fin 2 → ClockExpression C 2 primary :=
    fun j => if j = 0 then .primary 0 else .primary 1
  have hPrimary0 : primary 0 = qClock := by
    change (if (0 : Fin 2) = 0 then qClock else QClock) = qClock
    rw [ite_eq_left rfl]
  have hPrimary1 : primary 1 = QClock := by
    change (if (1 : Fin 2) = 0 then qClock else QClock) = QClock
    rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
  have hEval0 : ∀ x, (clockExpression 0).eval x = qClock.eval x := by
    intro x
    rw [show clockExpression 0 = .primary (0 : Fin 2) from ite_eq_left rfl]
    change (primary 0).eval x = qClock.eval x
    rw [hPrimary0]
  have hEval1 : ∀ x, (clockExpression 1).eval x = QClock.eval x := by
    intro x
    rw [show clockExpression 1 = .primary (1 : Fin 2) from
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    change (primary 1).eval x = QClock.eval x
    rw [hPrimary1]
  have hPrim0 : (clockExpression 0).IsPrimary := by
    rw [show clockExpression 0 = .primary (0 : Fin 2) from ite_eq_left rfl]
    exact trivial
  have hPrim1 : (clockExpression 1).IsPrimary := by
    rw [show clockExpression 1 = .primary (1 : Fin 2) from
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    exact trivial
  have href : ∀ t, C.reference t ∈ C.domain := by
    intro t
    simpa [RealFlagCoordinates.domain] using
      And.intro (C.reference_ordinary t) (C.reference_free t)
  have hRatioPt : ∀ t,
      (PrimitiveCertificate.additiveB S cert).clock 1 (arguments (C.reference t)) /
        (PrimitiveCertificate.additiveB S cert).clock 0 (arguments (C.reference t)) =
      QClock.eval (C.reference t) / qClock.eval (C.reference t) := by
    intro t
    rw [hclock0 (C.reference t) (href t), hclock1 (C.reference t) (href t)]
  have flagMap_arguments_cast {model model' : PrimitiveCertificate P.primitive.kernel}
      (h : model = model') (A : PrimitiveFlagMap model C) :
      (h ▸ A).arguments = A.arguments := by
    subst h
    rfl
  let flagB : PrimitiveFlagMap (.additiveB S cert) C := {
    primaryCount := 2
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
        rw [hi, ← hone, hEval1, hclock1 x hx]
    boundedArguments := bounded
    bounded_analytic := bounded_analytic
    bounded_identity := bounded_identity
    large_clock_regime := by
      refine ⟨hPrim1, (tendsto_congr hRatioPt).mpr hRatio,
        Or.inl ⟨(tendsto_congr (fun t => hclock0 (C.reference t) (href t))).mpr hqDiv, hPrim0⟩⟩
  }
  refine TerminalCallFlagInput.primitive (hmodel.symm ▸ flagB) ?_
  intro x hx
  rw [flagMap_arguments_cast hmodel.symm flagB]

#print axioms additive_b_large_clock_call_input

/-- An additive endpoint-layer call whose outer clock is one flag
combination and whose inner clock is a bounded ordinary input tending to
a limit greater than `1` is a primitive flag input. -/
def additive_b_finite_clock_call_input {D m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : PrimitiveCall D) (C : RealFlagCoordinates F n b)
    (map : Space (n + k) → Space D)
    (S : AdditiveBSpec) (cert : AdditiveBCertificate P.primitive.kernel S)
    (hmodel : P.primitive.model = .additiveB S cert)
    (qOrd : BoundedOrdinaryInput C.ordinaryDomain)
    (QClock : PrimaryCombination C)
    (hAnalytic : AnalyticOnNhd ℝ (fun x => P.arguments (map x)) C.domain)
    (admitted : ∀ x ∈ C.domain, P.arguments (map x) ∈ P.primitive.kernel.domain)
    (hclock0 : ∀ x ∈ C.domain,
      (PrimitiveCertificate.additiveB S cert).clock 0 (P.arguments (map x)) =
        qOrd.value (fun j => x (Fin.castAdd k j)))
    (hclock1 : ∀ x ∈ C.domain,
      (PrimitiveCertificate.additiveB S cert).clock 1 (P.arguments (map x)) = QClock.eval x)
    (q₀ : ℝ) (hq₀ : 1 < q₀)
    (hqLim : Tendsto (fun t =>
      qOrd.value (fun j => C.reference t (Fin.castAdd k j))) atTop (𝓝 q₀))
    (hRatio : Tendsto (fun t =>
      QClock.eval (C.reference t) /
        qOrd.value (fun j => C.reference t (Fin.castAdd k j))) atTop atTop)
    (bounded : Space n → Space P.argumentCount)
    (bounded_analytic : AnalyticOnNhd ℝ bounded C.ordinaryDomain)
    (bounded_identity : ∀ x ∈ C.domain,
      (PrimitiveCertificate.additiveB S cert).withoutClocks (P.arguments (map x)) =
        bounded (fun j => x (Fin.castAdd k j))) :
    TerminalCallFlagInput P C map := by
  let arguments : Space (n + k) → Space P.argumentCount := fun x => P.arguments (map x)
  let primary : Fin 1 → PrimaryCombination C := fun _ => QClock
  let clockExpression : Fin 2 → ClockExpression C 1 primary :=
    fun j => if j = 0 then .ordinary qOrd else .primary 0
  have hEval0 : ∀ x, (clockExpression 0).eval x =
      qOrd.value (fun j => x (Fin.castAdd k j)) := by
    intro x
    rw [show clockExpression 0 = .ordinary qOrd from ite_eq_left rfl]
    rfl
  have hEval1 : ∀ x, (clockExpression 1).eval x = QClock.eval x := by
    intro x
    rw [show clockExpression 1 = .primary (0 : Fin 1) from
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    rfl
  have hPrim1 : (clockExpression 1).IsPrimary := by
    rw [show clockExpression 1 = .primary (0 : Fin 1) from
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    exact trivial
  have href : ∀ t, C.reference t ∈ C.domain := by
    intro t
    simpa [RealFlagCoordinates.domain] using
      And.intro (C.reference_ordinary t) (C.reference_free t)
  have hRatioPt : ∀ t,
      (PrimitiveCertificate.additiveB S cert).clock 1 (arguments (C.reference t)) /
        (PrimitiveCertificate.additiveB S cert).clock 0 (arguments (C.reference t)) =
      QClock.eval (C.reference t) /
        qOrd.value (fun j => C.reference t (Fin.castAdd k j)) := by
    intro t
    rw [hclock0 (C.reference t) (href t), hclock1 (C.reference t) (href t)]
  have flagMap_arguments_cast {model model' : PrimitiveCertificate P.primitive.kernel}
      (h : model = model') (A : PrimitiveFlagMap model C) :
      (h ▸ A).arguments = A.arguments := by
    subst h
    rfl
  let flagB : PrimitiveFlagMap (.additiveB S cert) C := {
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
        rw [hi, ← hone, hEval1, hclock1 x hx]
    boundedArguments := bounded
    bounded_analytic := bounded_analytic
    bounded_identity := bounded_identity
    large_clock_regime := by
      refine ⟨hPrim1, (tendsto_congr hRatioPt).mpr hRatio,
        Or.inr ⟨q₀, hq₀, (tendsto_congr (fun t => hclock0 (C.reference t) (href t))).mpr hqLim⟩⟩
  }
  refine TerminalCallFlagInput.primitive (hmodel.symm ▸ flagB) ?_
  intro x hx
  rw [flagMap_arguments_cast hmodel.symm flagB]

#print axioms additive_b_finite_clock_call_input

end Hilbert16.RawPacketCovers
