import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-!
# The bounded arguments at the limiting ordinary point
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} {C : AdditiveACertificate K S}

/- Proof sketch. Let `t_q` be the ordinary part of `D.reference q`; `t_q → b`
(`D.ordinary_limit`) inside `D.ordinaryDomain`, where `G.boundedArguments` is analytic hence
continuous (`G.bounded_analytic`), so `G.boundedArguments t_q → G.boundedArguments b`. Since
`D.reference q ∈ D.domain` (`reference_ordinary`, `reference_free`), `G.bounded_identity` gives
`G.boundedArguments t_q = PrimitiveCertificate.withoutClocks (.additiveA S C) (G.arguments (D.reference q))`
`= C.layout.symm (0, 0, δ, χ, v, η)` where `C.layout (G.arguments (D.reference q)) = (q', Q', δ, χ, v, η)`;
`G.admitted` and `C.admitted` give the strict bounds for `δ, χ, v, η`; so every `G.boundedArguments t_q`
lies in `additiveABoundedClosure C` (`ContinuousLinearEquiv.apply_symm_apply`), which is closed
(preimage of closed conditions under the continuous `C.layout`); `IsClosed.mem_of_tendsto`. -/
private lemma isClosed_additiveABoundedClosure : IsClosed (additiveABoundedClosure C) := by
  have hL : Continuous C.layout := C.layout.continuous
  have h1 : IsClosed {y : Space a | (C.layout y).1 = 0} :=
    isClosed_eq (continuous_fst.comp hL) continuous_const
  have h2 : IsClosed {y : Space a | (C.layout y).2.1 = 0} :=
    isClosed_eq (continuous_fst.comp (continuous_snd.comp hL)) continuous_const
  have h3 : IsClosed {y : Space a | |(C.layout y).2.2.1| ≤ C.amplitude} :=
    isClosed_le (continuous_abs.comp (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp hL)))) continuous_const
  have h4 : IsClosed {y : Space a | ‖(C.layout y).2.2.2.1‖ ≤ C.amplitude} :=
    isClosed_le (continuous_norm.comp (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp hL))))) continuous_const
  have h5 : IsClosed {y : Space a | |(C.layout y).2.2.2.2.1| ≤ C.amplitude} :=
    isClosed_le (continuous_abs.comp (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp hL)))))) continuous_const
  have h6 : IsClosed {y : Space a | ‖(C.layout y).2.2.2.2.2 - S.parameterCenter‖ ≤ C.parameterSlack} :=
    isClosed_le (continuous_norm.comp ((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp hL))))).sub continuous_const)) continuous_const
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))

private lemma withoutClocks_layout (x : Space a) :
    C.layout (PrimitiveCertificate.withoutClocks (.additiveA S C) x) =
      (0, 0, (C.layout x).2.2.1, (C.layout x).2.2.2.1, (C.layout x).2.2.2.2.1, (C.layout x).2.2.2.2.2) := by
  dsimp [PrimitiveCertificate.withoutClocks]
  exact C.layout.apply_symm_apply _

private lemma withoutClocks_mem_additiveABoundedClosure (x : Space a) (hx : x ∈ K.domain) :
    PrimitiveCertificate.withoutClocks (.additiveA S C) x ∈ additiveABoundedClosure C := by
  have hadm := (C.admitted x).mp hx
  have h_app := withoutClocks_layout (C := C) x
  dsimp [additiveABoundedClosure]
  rw [h_app]
  dsimp only
  exact ⟨rfl, rfl, le_of_lt hadm.2.2.1, le_of_lt hadm.2.2.2.1,
    le_of_lt hadm.2.2.2.2.1, le_of_lt hadm.2.2.2.2.2⟩

/-- The bounded arguments of an admitted substitution at its limiting ordinary point lie
in the closed bounded box of the certificate. -/
theorem additiveA_boundedArguments_limit (G : PrimitiveFlagMap (.additiveA S C) D) :
    G.boundedArguments b ∈ additiveABoundedClosure C := by
  have h_tendsto : Tendsto (fun q => G.boundedArguments (fun j => D.reference q (Fin.castAdd k j)))
      atTop (𝓝 (G.boundedArguments b)) :=
    (G.bounded_analytic b D.ordinary_contains).continuousAt.tendsto.comp D.ordinary_limit
  have h_mem : ∀ q, G.boundedArguments (fun j => D.reference q (Fin.castAdd k j)) ∈
      additiveABoundedClosure C := by
    intro q
    have href : D.reference q ∈ D.domain := ⟨D.reference_ordinary q, D.reference_free q⟩
    have hid := G.bounded_identity (D.reference q) href
    rw [← hid]
    exact withoutClocks_mem_additiveABoundedClosure (G.arguments (D.reference q))
      (G.admitted (D.reference q) href)
  exact isClosed_additiveABoundedClosure.mem_of_tendsto h_tendsto (Eventually.of_forall h_mem)

end Hilbert16.AdditiveA
