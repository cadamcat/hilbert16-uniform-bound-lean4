import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.ExpFlagLogarithms
import Hilbert16.PacketCalculus.ExponentialTranslation
import Hilbert16.PacketCalculus.MonomialFormula
/-! # Chart normalization jets are jets of retained shift monomials -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {G : PrimitiveFlagMap model D} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension D}

/-- Independent jets at a point depend only on the values of the function on an open
neighbourhood of that point. -/
private theorem chartJet_eqOn {d : ℕ} {f g : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hfg : Set.EqOn f g U)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet word f x = complexIndependentJet word g x := by
  have hev : f =ᶠ[nhds x] g := by
    filter_upwards [hU.mem_nhds hx] with y hy using hfg hy
  have hall : ∀ u : List (ComplexDerivativeSlot d),
      complexIndependentJet u f =ᶠ[nhds x] complexIndependentJet u g := by
    intro u
    induction u with
    | nil => exact hev
    | cons slot rest ih =>
        filter_upwards [ih.fderiv (𝕜 := ℝ)] with y hy
        simp only [complexIndependentJet, hy]
  exact (hall word).self_of_nhds

/-- In `V.local_formula z hz`, the normalization atoms are precisely the current logarithms
(`Hilbert16.PacketCalculus.normalization_atoms`). On the ambient open set `W`, each local
logarithm representative exponentiates to `flagScales E` (`exp_flagLogarithms`), so
`normalization_eval` makes the local formula `exp (sum r.exponent * flagScales E)`.
The exponents before `r.band` vanish (`r.no_earlier`), giving exactly
`flagShiftFrom E r.band.val (-r.exponent)`. The two functions agree on `W`, hence have
identical independent jets at `T.input z` (`complexIndependentJet_eventuallyEq`).
Source: `04-calculus.tex:95–109,315–354`; `03-separation.tex:174–204`. -/
theorem chartNormalization_jet_eq_shift (J : FlagRawJet G word array E) (hm : 0 < m)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (Ev : PacketEvaluation (J.toCore hm) T) (sign : Bool) (r : NormalizationRequest m)
    (V : FormulaEvaluation Ev (PacketFormula.normalization sign r.band r.exponent)
      (T.geometry.room sign r.band).domain)
    (w : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    (hz : z ∈ (T.geometry.room sign r.band).domain) :
    V.jet w z = complexIndependentJet w
      (flagShiftFrom E r.band.val (fun l => -r.exponent l)) (T.input z) := by
  obtain ⟨W, v, hW_open, hxW, hatoms, -, hjet⟩ := V.local_formula z hz
  -- On `W`, every logarithm atom of the normalization formula is the chart scale.
  have hscale : ∀ i : Fin m, ∀ x ∈ W,
      Complex.exp (v (PacketAtom.logarithm sign r.band i) x) = flagScales E x i := by
    intro i x hx
    have hmem : PacketAtom.logarithm (C := J.toCore hm) sign r.band i ∈
        (PacketFormula.normalization (C := J.toCore hm) sign r.band r.exponent).atoms :=
      (Hilbert16.PacketCalculus.normalization_atoms sign r.band r.exponent _).mpr ⟨i, rfl⟩
    obtain ⟨rr, -, hsub, heq⟩ := hatoms _ hmem
    rw [heq hx]
    exact exp_flagLogarithms E rr (hsub hx) i
  rw [hjet w]
  refine chartJet_eqOn hW_open ?_ w hxW
  intro x hx
  have hL : ∑ i : Fin m, (r.exponent i : ℂ) * Complex.exp (v (PacketAtom.logarithm sign r.band i) x)
      = ∑ i : Fin m, (r.exponent i : ℂ) * flagScales E x i :=
    Finset.sum_congr rfl (fun i _ => by rw [hscale i x hx])
  -- Exponents before the band vanish, so the sum runs over the nodes from the band on.
  have hsum : ∑ i : Fin m, (r.exponent i : ℂ) * flagScales E x i =
      ∑ l : Fin m, (if r.band.val ≤ l.val then (r.exponent l : ℂ) * flagScales E x l else 0) := by
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : r.band.val ≤ l.val
    · simp [hl]
    · have hlt : l < r.band := Fin.lt_def.mpr (by omega)
      simp [hl, r.no_earlier l hlt]
  have hneg : -∑ l : Fin m, (if r.band.val ≤ l.val then ((-r.exponent l : ℝ) : ℂ) * flagScales E x l else 0)
      = ∑ l : Fin m, (if r.band.val ≤ l.val then (r.exponent l : ℂ) * flagScales E x l else 0) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro l _
    split_ifs <;> push_cast <;> ring
  rw [Hilbert16.PacketCalculus.normalization_eval, hL, hsum]
  simp only [flagShiftFrom]
  rw [← hneg]

end Hilbert16.AdditiveA
