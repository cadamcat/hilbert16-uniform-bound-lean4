import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedFamilyGrowth
import Hilbert16.ExponentialMonomial.JetBoundDef
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.BandApprox
import Hilbert16.OwningSymbols.Pending.SymbolScaleGerms
import Hilbert16.OwningSymbols.Pending.SymbolScaleJetGrowth
import Hilbert16.OwningSymbols.SymbolBand
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-!
# The band approximation of an owning symbol at nonpositive cutoffs

Source: 04-calculus.tex:356–390.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. The support of `symbolSeries` is nonnegative (`TailSeries.nonneg`), so for
every cutoff `c₀ ≤ c ≤ 0` the terms are empty (`TailSeries.mem_terms`) and `reps`/`coef_growth`
are vacuous. `smooth`: `symbolGerm` is the value of a representative of
`owningDerivativeFunction` at the lift of band `i` (it exists: `owningDerivative_local_coverage`,
fringe ⊆ room), smooth on its open domain. `approx`: near the point `symbolGerm = -X`
(`symbolScale_germs`, parts 3 and 4, `X = scaleSlotJet`), so its jets are those of `-X`
(`complexIndependentJet_congr`, ImplicitRoots/Defects.lean; `jetBound_const_mul` with `-1`);
`symbolScaleJet_growth` (with `hNW`) with `L = ε` gives `K e^{εY} ≤ K e^{-(c₀-ε)Y}` (`-c₀ ≥ 0`, `Y ≥ 1` from
`displayedGrowth_point` with `displayedGrowthThreshold A` added to the threshold). -/
private theorem familyThreshold_cat {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {H₁ H₂ : RateThreshold m}
    (h₁ : FamilyThreshold A H₁) (h₂ : FamilyThreshold A H₂) :
    FamilyThreshold A ⟨H₁.comparisons ++ H₂.comparisons⟩ := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact h₁ e he
  · exact h₂ e he

private theorem terms_empty_of_nonpos {C : PacketCore Tag F n b} {D : PacketData C}
    {i : Fin m} {hi : i.val + 1 < m} (s : TailSeries C D i hi) {c₀ : ℝ} (hc₀ : c₀ ≤ 0) :
    s.terms c₀ = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  rw [TailSeries.mem_terms] at ha
  have := s.nonneg a ha.1
  linarith

private theorem jet_neg {d : ℕ} (w : List (ComplexDerivativeSlot d))
    (f : ComplexSpace d → ℂ) :
    complexIndependentJet w (fun x => -f x) = fun x => -complexIndependentJet w f x := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    obtain ⟨j, im⟩ := s
    funext x
    show fderiv ℝ (complexIndependentJet w (fun x => -f x)) x _ =
      -fderiv ℝ (complexIndependentJet w f) x _
    rw [ih]
    have h : (fun x => -complexIndependentJet w f x) = -(complexIndependentJet w f) := rfl
    rw [h, fderiv_neg]
    rfl

/-- For a maximal cutoff `c ≤ 0` no exponent lies below any cutoff, and the band approximation
of the owning symbol is its growth: `-X` with every positive exponential loss.
Source: 04-calculus.tex:356–390. -/
theorem symbolApprox_nonpositive (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m)
    (hi : i.val + 1 < m) (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ slot' : ComplexDerivativeSlot (n + k),
      SymbolTail C D q slot')
    (hsource : LaterSlotSources C D i hi slot σ)
    {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
    (B : DifferentiatedPacketBounds A E) (N : ℕ) (ε c : ℝ) (hε : 0 < ε) (hc : c ≤ 0)
    (hNW : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N + 1 → w ∈ W.derivatives) :
    BandApprox A E (symbolGerm C i slot A E) (symbolSeries C D i hi slot σ hsource) N ε c := by
  set s := symbolSeries C D i hi slot σ hsource
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a sign z hz
    have hzdom : z ∈ ((A.test a).geometry.room sign i).domain :=
      BandRoom.belowSide_subset_domain _ (BandRoom.fringe_subset_belowSide _ hz.1)
    obtain ⟨W, r, hW, hzW, htag, hcov⟩ :=
      owningDerivative_local_coverage (E a) sign i slot z hzdom
    have hx : (A.test a).input z ∈ (owningDerivativeFunction C sign i slot).domain r :=
      hcov z ⟨hzW, hzdom⟩
    have hrep : RepresentativeAt (owningDerivativeFunction C sign i slot)
        ((E a).lift sign i) ((A.test a).input z) := ⟨r, hx, htag⟩
    have hne : Nonempty (RepresentativeAt (owningDerivativeFunction C sign i slot)
        ((E a).lift sign i) ((A.test a).input z)) := ⟨hrep⟩
    refine ⟨(owningDerivativeFunction C sign i slot).domain hne.some.representative,
      (owningDerivativeFunction C sign i slot).domain_open hne.some.representative,
      hne.some.contains, ?_⟩
    unfold symbolGerm repValue
    simp only [hne, ↓reduceDIte]
    exact (owningDerivativeFunction C sign i slot).smooth hne.some.representative
  · intro c' hc' hclt
    have := s.nonneg c' hc'
    linarith
  · intro c' hc' hclt
    have := s.nonneg c' hc'
    linarith
  · intro c₀ hc₀
    have hgrowth := symbolScaleJet_growth C i slot A E B N ε hε hNW
    obtain ⟨K₀, H₀, hH₀, hbound⟩ := hgrowth
    set H := (⟨H₀.comparisons ++ (displayedGrowthThreshold A).comparisons⟩ : RateThreshold m)
    have hH : FamilyThreshold A H :=
      familyThreshold_cat hH₀ (displayedGrowthThreshold_expressions A)
    refine ⟨max 0 K₀, H, hH, ?_⟩
    intro a sign z hz hr ρ r
    have hrH₀ : H₀.Ready (A.test a).path z.re := fun e he => hr e (List.mem_append_left _ he)
    have hrDisp : (displayedGrowthThreshold A).Ready (A.test a).path z.re :=
      fun e he => hr e (List.mem_append_right _ he)
    have hterms : s.terms c₀ = ∅ := terms_empty_of_nonpos s (hc₀.trans hc)
    have hsum : ∀ y, (∑ c' ∈ (s.terms c₀).attach, bandWeight ρ c'.1 y *
        ((s.coef c'.1).fn sign).value (r c'.1 c'.2).representative y) = 0 := by
      intro y
      apply Finset.sum_eq_zero
      intro c' _
      have hnot := Finset.eq_empty_iff_forall_notMem.mp hterms c'.1
      exact False.elim (hnot c'.2)
    have hfun : (fun y => symbolGerm C i slot A E a sign z y -
        ∑ c' ∈ (s.terms c₀).attach, bandWeight ρ c'.1 y *
          ((s.coef c'.1).fn sign).value (r c'.1 c'.2).representative y) =
      symbolGerm C i slot A E a sign z := by
      funext y
      rw [hsum y, sub_zero]
    rw [hfun]
    intro w hw
    set x := (A.test a).input z
    have hzdom : z ∈ ((A.test a).geometry.room sign i).domain :=
      BandRoom.belowSide_subset_domain _ (BandRoom.fringe_subset_belowSide _ hz.1)
    obtain ⟨-, -, hscale, hsymb⟩ := symbolScale_germs C (E a) sign i slot z hzdom
    have heq : symbolGerm C i slot A E a sign z =ᶠ[nhds x]
        fun y => - scaleSlotJet C sign i ((E a).lift sign i) x slot y := by
      change repValue (owningDerivativeFunction C sign i slot) ((E a).lift sign i) ((A.test a).input z) =ᶠ[nhds x]
        fun y => - scaleSlotJet C sign i ((E a).lift sign i) ((A.test a).input z) slot y
      filter_upwards [hsymb, hscale] with y hy1 hy2
      rw [hy1, hy2]
    have hjet_eq : complexIndependentJet w (symbolGerm C i slot A E a sign z) x =
        - complexIndependentJet w (scaleSlotJet C sign i ((E a).lift sign i) x slot) x := by
      have h1 := (complexIndependentJet_eventuallyEq heq w).self_of_nhds
      have h2 := congrFun (jet_neg w (scaleSlotJet C sign i ((E a).lift sign i) x slot)) x
      exact h1.trans h2
    have hnorm_eq : ‖complexIndependentJet w (symbolGerm C i slot A E a sign z) x‖ =
        ‖complexIndependentJet w (scaleSlotJet C sign i ((E a).lift sign i) x slot) x‖ := by
      rw [hjet_eq, norm_neg]
    set Y := (((A.test a).geometry.determination sign i).scale i z).re
    have hzbelow := BandRoom.fringe_subset_belowSide ((A.test a).geometry.room sign i) hz.1
    have hY : 1 ≤ Y := (displayedGrowth_point A a hzbelow hrDisp).1
    have h_diff : ε ≤ -(c₀ - ε) := by linarith
    have h_exp_le : ε * Y ≤ -(c₀ - ε) * Y :=
      mul_le_mul_of_nonneg_right h_diff (by linarith)
    calc
      ‖complexIndependentJet w (symbolGerm C i slot A E a sign z) x‖
        = ‖complexIndependentJet w (scaleSlotJet C sign i ((E a).lift sign i) x slot) x‖ := hnorm_eq
      _ ≤ K₀ * Real.exp (ε * Y) := hbound a sign z hz hrH₀ w hw
      _ ≤ max 0 K₀ * Real.exp (ε * Y) :=
        mul_le_mul_of_nonneg_right (le_max_right 0 K₀) (Real.exp_pos _).le
      _ ≤ max 0 K₀ * Real.exp (-(c₀ - ε) * Y) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h_exp_le) (le_max_left 0 K₀)

end Hilbert16.OwningSymbols
