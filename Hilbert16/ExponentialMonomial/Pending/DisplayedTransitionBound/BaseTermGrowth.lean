import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.CommonTaylorRooms
import Hilbert16.ExponentialMonomial.DisplayedFamilyGrowth
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.DisplayedSourceMargin
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepFactorProductBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TermComplexity
import Hilbert16.ExponentialMonomial.Pending.RestrictedTaylorValues
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.TaylorGrowth
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
/-! # Growth of the next-band base term without its expanded factors -/

noncomputable section

open Classical
open scoped BigOperators

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open Hilbert16.PacketCalculus.SourceAlgebra

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Removing the factors and earlier rates decreases the numerical growth
bound of a term at nonnegative growth arguments. -/
theorem BandExpansion.baseTerm_growth_le {d : ℕ} (F : FlagSignature m k)
    (τ : TaylorTerm m d) (N : ℕ) {G Y : ℝ} (hG : 0 ≤ G) (hY : 0 ≤ Y) :
    termGrowthBound F (BandExpansion.baseTerm τ) N G Y ≤ termGrowthBound F τ N G Y := by
  have hmu : (∑ l, |(BandExpansion.baseTerm τ).rate l|) ≤ ∑ l, |τ.rate l| := by
    apply Finset.sum_le_sum
    intro l _
    dsimp [BandExpansion.baseTerm, BandExpansion.laterRate]
    split_ifs <;> simp
  have hbase : 1 ≤ (2 : ℝ) ^ N * Real.exp G :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (Real.one_le_exp hG)
  have hnf : 1 ≤ ((2 : ℝ) ^ N * Real.exp G) ^ τ.factors.length := by
    simpa using pow_le_pow_right₀ hbase (Nat.zero_le τ.factors.length)
  have hscale := scaleGrowthBound_nonneg F N G Y
  have hP : 0 ≤ ∑ l, (τ.background l : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hMu : 0 ≤ ∑ l, |τ.rate l| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  unfold termGrowthBound termBoundShape
  simp only [BandExpansion.baseTerm, List.length_nil, pow_zero]
  change (∑ l, |BandExpansion.laterRate d τ.rate l|) ≤ ∑ l, |τ.rate l| at hmu
  generalize hMuB : (∑ l, |BandExpansion.laterRate d τ.rate l|) = MuB at *
  have hMuB0 : 0 ≤ MuB := by
    rw [← hMuB]
    exact Finset.sum_nonneg fun l _ => abs_nonneg _
  gcongr

/-- The fixed side guard pays a quarter-phase margin for the full source
child growth constant. -/
theorem eight_mul_sourceChildConst_le_sideNeed
    (F : FlagSignature m k) (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (R : PacketRequest m n k b) (K : ℝ) :
    8 * (displayedRequestConst F C γ
      (displayedSourceChildRequest F C γ scaleCoeff R).labels R.derivatives + 1) ≤
      displayedSideNeed F C γ scaleCoeff R K := by
  let A := displayedRequestConst F C γ
    (displayedSourceChildRequest F C γ scaleCoeff R).labels R.derivatives
  have hA : 0 ≤ A := displayedRequestConst_nonneg F C γ _ _
  have hmargin := displayedSourceMargin_spec F C γ scaleCoeff R
  have hfringe : 8 * (A + 1) ≤ displayedFringeSideNeed F C γ scaleCoeff R K := by
    unfold displayedFringeSideNeed
    rw [le_div_iff₀ hmargin.1]
    have hmul := mul_le_mul_of_nonneg_left hmargin.2.1 (by positivity : 0 ≤ 8 * (A + 1))
    have bound : (|K| + 3) * A + |K| + 1 ≤
        displayedGrowthTransport F C γ scaleCoeff (displayedSourceChildRequest F C γ scaleCoeff R) K :=
      displayedGrowthTransport_ge_labels F C γ scaleCoeff (displayedSourceChildRequest F C γ scaleCoeff R) K
    nlinarith [abs_nonneg K, mul_nonneg (abs_nonneg K) hA]
  have hR := displayedRequestConst_nonneg F C γ R.labels R.derivatives
  have htransport : 0 ≤ 4 * (displayedGrowthTransport F C γ scaleCoeff R K + 1) := by
    linarith [displayedGrowthTransport_ge_abs F C γ scaleCoeff R K, abs_nonneg K]
  change 8 * (A + 1) ≤ _
  unfold displayedSideNeed
  linarith [le_abs_self (displayedFringeSideNeed F C γ scaleCoeff R K)]

/-- The base term in any common child room has the growth constant of its
actual parent, and hence the finite source-child request's common constant. -/
theorem displayedBaseTerm_jet_growth
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    {R Q : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b Q ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (τ : TaylorTerm m t.band.val) (hτ : τ ∈ displayedTerms C γ t.sign t.band t.prefixValues)
    (hnext : t.band.val + 1 < m) (idx : ι)
    {word : List (ComplexDerivativeSlot (n + k))} (hw : word ∈ R.derivatives)
    {z : ℂ} (hz : z ∈ ((A.test idx).geometry.room t.sign t.band).fringe)
    (hr : (displayedGrowthThreshold A).Ready (A.test idx).path z.re)
    {terms : List (TaylorTerm m (t.band.val + 1))}
    (S : TaylorRoom C t.sign ⟨t.band.val + 1, hnext⟩ terms)
    (hxS : (A.test idx).input z ∈ S.domain)
    (hS : S.room.lift = (E idx).lift t.sign ⟨t.band.val + 1, hnext⟩)
    {G : ℝ} (hG : 0 ≤ G)
    (hbg : ∀ l v, v.Sublist word →
      ‖((E idx).background t.sign ⟨t.band.val + 1, hnext⟩ l).jet v z‖ ≤ Real.exp G) :
    ‖complexIndependentJet word (fun x => (BandExpansion.baseTerm τ).value (S.valuation x))
      ((A.test idx).input z)‖ ≤
      Real.exp (displayedRequestConst F C γ
        (displayedSourceChildRequest F C γ scaleCoeff R).labels R.derivatives *
        (G + (((A.test idx).geometry.determination t.sign ⟨t.band.val + 1, hnext⟩).scale
          ⟨t.band.val + 1, hnext⟩ z).re + 1)) := by
  have hzN := (fringe_subset_next_belowSide (A.test idx).geometry hnext hz).1
  obtain ⟨hY1, hbgv, hscale⟩ := displayedGrowth_point A idx hzN hr
  let Y := (((A.test idx).geometry.determination t.sign ⟨t.band.val + 1, hnext⟩).scale
    ⟨t.band.val + 1, hnext⟩ z).re
  have hY : 0 ≤ Y := zero_le_one.trans hY1
  have hnone : termFactors [BandExpansion.baseTerm τ] = ∅ := by
    simp [termFactors, BandExpansion.baseTerm]
  let Sb := S.restrictTerms [BandExpansion.baseTerm τ] (by rw [hnone]; exact Finset.empty_subset _)
  have hspec := TaylorRoom.restrictTerms_spec S [BandExpansion.baseTerm τ]
    (by rw [hnone]; exact Finset.empty_subset _)
  have hfun : (fun x => (BandExpansion.baseTerm τ).value (S.valuation x)) = Sb.value := by
    funext x
    simpa using (hspec.2 x).symm
  rw [hfun]
  have hjet := TaylorRoom.jet_le_growthBound (E idx) Sb hS hzN.1 (hspec.1 hxS) word hG hY
    (fun f => False.elim (by simpa [hnone] using f.2)) hbg hscale
    (fun _ _ l _ => (Complex.re_le_norm _).trans (hbgv l))
    (fun l hl => belowSide_later_re_le (A.test idx).geometry hl hzN)
  simp only [taylorGrowthBound, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hjet
  have hnonneg : ∀ σ : TaylorTerm m t.band.val, 0 ≤ termGrowthBound F σ word.length G Y := by
    intro σ
    unfold termGrowthBound termBoundShape
    have := scaleGrowthBound_nonneg F word.length G Y
    positivity
  have hsingle : termGrowthBound F τ word.length G Y ≤
      taylorGrowthBound F (displayedTerms C γ t.sign t.band t.prefixValues) word.length G Y :=
    List.single_le_sum (by
      intro v hv
      obtain ⟨σ, -, rfl⟩ := List.mem_map.mp hv
      exact hnonneg σ) _ (List.mem_map.mpr ⟨τ, hτ, rfl⟩)
  have hterm := displayedTermConst_le_request F C γ
    (displayedSourceChildRequest_parent_mem F C γ scaleCoeff R t ht) hw
  exact ((hjet.trans (BandExpansion.baseTerm_growth_le F τ word.length hG hY)).trans hsingle).trans
    ((taylorGrowthBound_le_displayedTermConst F C γ t.sign t.band t.prefixValues word.length hG hY).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hterm (by linarith))))

end Hilbert16.ExponentialMonomial
