import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.ExponentialTranslation
import Hilbert16.PacketCalculus.MonomialFormula
/-! # Normalization jets on a common frame

Source: 03-separation.tex:191–204; 04-calculus.tex:416–429.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus
open Filter
open scoped Topology BigOperators

/-- Transport the tag of a representative along an equality of lifted functions. -/
private theorem normalizationJet_cast_tag {Tag : Type} {d : ℕ} {g g' : LiftedFunction Tag d}
    (h : g = g') (r : g.Representative) :
    g'.tag (cast (congrArg LiftedFunction.Representative h) r) = g.tag r := by
  subst h
  rfl

/-- Transport the value of a representative along an equality of lifted functions. -/
private theorem normalizationJet_cast_value {Tag : Type} {d : ℕ} {g g' : LiftedFunction Tag d}
    (h : g = g') (r : g.Representative) (x : ComplexSpace d) :
    g'.value (cast (congrArg LiftedFunction.Representative h) r) x = g.value r x := by
  subst h
  rfl

/-- Transport the domain of a representative along an equality of lifted functions. -/
private theorem normalizationJet_cast_domain {Tag : Type} {d : ℕ} {g g' : LiftedFunction Tag d}
    (h : g = g') (r : g.Representative) :
    g'.domain (cast (congrArg LiftedFunction.Representative h) r) = g.domain r := by
  subst h
  rfl

/-- Independent jets at a point depend only on the germ of the function there. -/
private theorem normalizationJet_eventuallyEq {d : ℕ} {f g : ComplexSpace d → ℂ}
    {x : ComplexSpace d} (h : f =ᶠ[𝓝 x] g) (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word f =ᶠ[𝓝 x] complexIndependentJet word g := by
  induction word with
  | nil => exact h
  | cons slot word ih =>
      have hd := ih.fderiv (𝕜 := ℝ)
      filter_upwards [hd] with y hy
      simp only [complexIndependentJet, hy]

/- Proof sketch: follow the local-formula overlap argument of
`polyOutNormalization_jet_eq_base` (PacketCalculus/PolySources.lean) and the private
`normalization_jet_eq_of_lift` (FrameMaps/Pending/DisplayedMapScale.lean).
At the common ambient input, intersect the two local formula neighborhoods. Rewrite
logarithm representatives using hlog; hlift and logarithm_lift give equal tags, hence
LiftedFunction.overlap gives equal formula germs. Use complexIndependentJet_eventuallyEq. -/
/-- Normalization formulas built from the same logarithms and band lift have the same
independent jets wherever both are defined on the same ambient input.
Source: 03-separation.tex:191–204; 04-calculus.tex:416–429. -/
theorem normalizationJet_eq_of_same_logarithm {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C₁ C₂ : PacketCore Tag F n b}
    {R₁ R₂ : PacketRequest m n k b}
    {T₁ : PacketTest F n b R₁} {T₂ : PacketTest F n b R₂}
    (E₁ : PacketEvaluation C₁ T₁) (E₂ : PacketEvaluation C₂ T₂)
    (sign : Bool) (r : NormalizationRequest m)
    (hlog : ∀ l, C₂.logarithm sign r.band l = C₁.logarithm sign r.band l)
    (hlift : E₂.lift sign r.band = E₁.lift sign r.band)
    (hinput : T₂.input = T₁.input) {D₁ D₂ : Set ℂ}
    (N₁ : FormulaEvaluation E₁ (PacketFormula.normalization sign r.band r.exponent) D₁)
    (N₂ : FormulaEvaluation E₂ (PacketFormula.normalization sign r.band r.exponent) D₂)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz₁ : z ∈ D₁) (hz₂ : z ∈ D₂) : N₂.jet word z = N₁.jet word z := by
  obtain ⟨WM, vM, hWM_open, hxM, hM_atoms, -, hM_jet⟩ := N₂.local_formula z hz₂
  obtain ⟨WN, vN, hWN_open, hxN, hN_atoms, -, hN_jet⟩ := N₁.local_formula z hz₁
  let x₀ := T₁.input z
  have h_open : IsOpen (WM ∩ WN) := hWM_open.inter hWN_open
  have hx₀ : x₀ ∈ WM ∩ WN := by
    refine ⟨?_, hxN⟩
    have h := hxM
    rw [hinput] at h
    exact h
  have heq : Set.EqOn
      ((PacketFormula.normalization (C := C₂) sign r.band r.exponent).eval vM)
      ((PacketFormula.normalization (C := C₁) sign r.band r.exponent).eval vN)
      (WM ∩ WN) := by
    intro w hw
    have hval : ∀ l : Fin m,
        vM (.logarithm sign r.band l) w = vN (.logarithm sign r.band l) w := by
      intro l
      have haM : (PacketAtom.logarithm sign r.band l : PacketAtom C₂) ∈
          (PacketFormula.normalization (C := C₂) sign r.band r.exponent).atoms := by
        rw [normalization_atoms]
        exact ⟨l, rfl⟩
      have haN : (PacketAtom.logarithm sign r.band l : PacketAtom C₁) ∈
          (PacketFormula.normalization (C := C₁) sign r.band r.exponent).atoms := by
        rw [normalization_atoms]
        exact ⟨l, rfl⟩
      obtain ⟨rM, htagM, hdomM, hvalM⟩ := hM_atoms _ haM
      obtain ⟨rN, htagN, hdomN, hvalN⟩ := hN_atoms _ haN
      have hfun : C₂.logarithm sign r.band l = C₁.logarithm sign r.band l := hlog l
      let rM' : (C₁.logarithm sign r.band l).Representative :=
        cast (congrArg LiftedFunction.Representative hfun) rM
      have htag :
          (C₁.logarithm sign r.band l).tag rM' =
            (C₁.logarithm sign r.band l).tag rN := by
        have h1 : (C₁.logarithm sign r.band l).tag rM' = E₁.lift sign r.band := by
          rw [normalizationJet_cast_tag hfun rM]
          exact htagM.trans ((E₂.logarithm_lift sign r.band l).trans hlift)
        have h2 : (C₁.logarithm sign r.band l).tag rN = E₁.lift sign r.band :=
          htagN.trans (E₁.logarithm_lift sign r.band l)
        exact h1.trans h2.symm
      have hoverlap := (C₁.logarithm sign r.band l).overlap rM' rN htag
      have hw_dom : w ∈ (C₁.logarithm sign r.band l).domain rM' ∩
          (C₁.logarithm sign r.band l).domain rN := by
        refine ⟨?_, hdomN hw.2⟩
        rw [normalizationJet_cast_domain hfun rM]
        exact hdomM hw.1
      exact ((hvalM hw.1).trans (normalizationJet_cast_value hfun rM w).symm).trans
        ((hoverlap hw_dom).trans (hvalN hw.2).symm)
    have hsum :
        (∑ l, (r.exponent l : ℂ) * Complex.exp (vM (.logarithm sign r.band l) w)) =
          (∑ l, (r.exponent l : ℂ) * Complex.exp (vN (.logarithm sign r.band l) w)) :=
      Finset.sum_congr (s₁ := Finset.univ) rfl
        (fun l _ => congrArg (fun t : ℂ => (r.exponent l : ℂ) * Complex.exp t) (hval l))
    have hterm := congrArg Complex.exp hsum
    exact (normalization_eval sign r.band r.exponent vM w).trans
      (hterm.trans (normalization_eval sign r.band r.exponent vN w).symm)
  have hloc : ((PacketFormula.normalization (C := C₂) sign r.band r.exponent).eval vM) =ᶠ[𝓝 x₀]
      ((PacketFormula.normalization (C := C₁) sign r.band r.exponent).eval vN) := by
    filter_upwards [h_open.mem_nhds hx₀] with y hy
    exact heq hy
  have hjet_eq := (normalizationJet_eventuallyEq hloc word).self_of_nhds
  rw [hM_jet word, hN_jet word, hinput]
  exact hjet_eq

end Hilbert16.FramePolynomial
