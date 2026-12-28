import Mathlib.Data.NNReal.Basic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.PathEstimates.Construction.RealPaths
import Hilbert16.PackageProofs.PathEstimates.Construction.Tail
import Hilbert16.PackageProofs.RetainedContours.Construction.Buffered
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
import Hilbert16.PackageProofs.UniformContours.SourceInputs.UniformRows
/-!
# Common backgrounds and a common error modulus

The backgrounds of all band determinations of a controlled variation are
compared with one real Taylor polynomial, so consecutive bands agree to order
`t^(J+1)`. The gap ratios of all paths of a tail are dominated by one
vanishing modulus, since only finitely many paths have started before a given
real part and the gaps of the others are uniformly large.
-/

noncomputable section

namespace Hilbert16.PackageProofs.UniformContours

open Hilbert16.PackageProofs.RetainedContours
open Hilbert16.Blueprint Hilbert16.PackageProofs.PathEstimates
open Set Filter
open scoped Topology NNReal

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J N : ℕ} {V : ControlledPathVariations X J}

theorem atHeight_eq_line (σ : Bool) (u t : ℝ) :
    atHeight σ u t = (u : ℂ) + Complex.I * ((lateralSign σ * t : ℝ) : ℂ) := by
  simp [atHeight]

/-- Two band determinations of a controlled variation have close backgrounds. -/
theorem background_close (V : ControlledPathVariations X J) (q : ℕ) (hq : V.first ≤ q)
    (σ : Bool) {j j' : Fin m} {u t : ℝ}
    (hz : atHeight σ u t ∈ angularRange (V.path q) j V.width ((V.path q).anchor - B))
    (hz' : atHeight σ u t ∈ angularRange (V.path q) j' V.width ((V.path q).anchor - B))
    (i : Fin m) :
    ‖(V.determination q σ j').background (atHeight σ u t) i -
      (V.determination q σ j).background (atHeight σ u t) i‖ ≤
        2 * V.constant * |t| ^ (J + 1) := by
  have e1 := V.current_background q hq σ j i hz
  have e2 := V.current_background q hq σ j' i hz'
  simp only at e1 e2
  rw [← e1, ← e2]
  have hd1 := V.background_domain q hq σ j i hz
  have hd2 := V.background_domain q hq σ j' i hz'
  rw [atHeight_eq_line] at hd1 hd2 ⊢
  have c1 := (V.background q σ j i).comparison 0 (Nat.zero_le _) u (lateralSign σ * t) hd1
  have c2 := (V.background q σ j' i).comparison 0 (Nat.zero_le _) u (lateralSign σ * t) hd2
  simp only [realJet, Function.iterate_zero, id, Nat.sub_zero] at c1 c2
  have href : (V.background q σ j i).reference = (V.background q σ j' i).reference := by
    funext v; rw [V.real_background q σ j i v, V.real_background q σ j' i v]
  rw [href] at c1
  have hb1 := V.background_bound q σ j i
  have hb2 := V.background_bound q σ j' i
  have habs : |lateralSign σ * t| = |t| := by rw [abs_mul, abs_lateralSign, one_mul]
  rw [habs] at c1 c2
  have hp : 0 ≤ |t| ^ (J + 1) := by positivity
  calc ‖(V.background q σ j' i).value ((u : ℂ) + Complex.I * ((lateralSign σ * t : ℝ) : ℂ)) -
        (V.background q σ j i).value ((u : ℂ) + Complex.I * ((lateralSign σ * t : ℝ) : ℂ))‖
      ≤ ‖(V.background q σ j' i).value ((u : ℂ) + Complex.I * ((lateralSign σ * t : ℝ) : ℂ)) -
          realTaylor J (V.background q σ j' i).reference u (lateralSign σ * t)‖ +
        ‖(V.background q σ j i).value ((u : ℂ) + Complex.I * ((lateralSign σ * t : ℝ) : ℂ)) -
          realTaylor J (V.background q σ j' i).reference u (lateralSign σ * t)‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub
          ((V.background q σ j' i).value ((u : ℂ) + Complex.I * ((lateralSign σ * t : ℝ) : ℂ)))
          (realTaylor J (V.background q σ j' i).reference u (lateralSign σ * t))
          ((V.background q σ j i).value ((u : ℂ) + Complex.I * ((lateralSign σ * t : ℝ) : ℂ)))
        rwa [norm_sub_rev (realTaylor J _ u _)] at this
    _ ≤ (V.background q σ j' i).constant * |t| ^ (J + 1) +
        (V.background q σ j i).constant * |t| ^ (J + 1) := add_le_add c2 c1
    _ ≤ V.constant * |t| ^ (J + 1) + V.constant * |t| ^ (J + 1) :=
        add_le_add (mul_le_mul_of_nonneg_right hb2 hp) (mul_le_mul_of_nonneg_right hb1 hp)
    _ = 2 * V.constant * |t| ^ (J + 1) := by ring

end Hilbert16.PackageProofs.UniformContours

namespace Hilbert16.PackageProofs.UniformContours

open Hilbert16.PackageProofs.RetainedContours
open Hilbert16.Blueprint Hilbert16.PackageProofs.PathEstimates
open Set Filter
open scoped Topology NNReal

variable {m k : ℕ} {F : FlagSignature m k}

theorem tendsto_gapSum {P : FreePath F} {D : Bool → Fin m → BandDetermination P} {N : ℕ}
    {width start : ℝ} (H : PathEstimates P D N width start) {C : ℝ} (hC : 0 ≤ C) (Pw : ℕ) :
    Tendsto (gapSum C Pw P) atTop (𝓝 0) := by
  have hterm : ∀ p : Fin m × Fin m, Tendsto (fun u => if p.1 < p.2 then
      |gapRatio C Pw (P.referenceLog p.1 u - P.referenceLog p.2 u)| else 0) atTop (𝓝 0) := by
    intro p
    by_cases hp : p.1 < p.2
    · simp only [hp, if_true]
      have h := (tendsto_gapRatio hC Pw).comp (H.gap_diverges p.1 p.2 hp)
      have := (continuous_abs.tendsto (0 : ℝ)).comp h
      simpa [Function.comp_def] using this
    · simp only [hp, if_false]; exact tendsto_const_nhds
  have hs := tendsto_finsetSum (Finset.univ : Finset (Fin m × Fin m)) (fun p _ => hterm p)
  simp only [Finset.sum_const_zero] at hs
  exact hs

/-- If all gaps are at least `M`, the gap sum is controlled by the gap ratios beyond `M`. -/
theorem gapSum_le_of_gaps {C : ℝ} {Pw : ℕ} {P : FreePath F} {u M η : ℝ} (hη : 0 ≤ η)
    (hM : ∀ G, M ≤ G → |gapRatio C Pw G| ≤ η)
    (hgap : ∀ i l : Fin m, i < l → M ≤ P.referenceLog i u - P.referenceLog l u) :
    gapSum C Pw P u ≤ (Fintype.card (Fin m × Fin m) : ℝ) * η := by
  unfold gapSum
  calc (∑ p : Fin m × Fin m, if p.1 < p.2 then
        |gapRatio C Pw (P.referenceLog p.1 u - P.referenceLog p.2 u)| else 0)
      ≤ ∑ _p : Fin m × Fin m, η := by
        apply Finset.sum_le_sum
        intro p _
        split_ifs with hp
        · exact hM _ (hgap p.1 p.2 hp)
        · exact hη
    _ = (Fintype.card (Fin m × Fin m) : ℝ) * η := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable {A : FlagSequence F} {B : ℝ} {X : ExplicitFlagPaths A B} {J N : ℕ}
  {V : ControlledPathVariations X J}

/-- An index after which every path starts beyond `u`. -/
def startIdx (V : ControlledPathVariations X J) (u : ℝ) : ℕ :=
  Classical.choose (eventually_atTop.1 ((tendsto_startOf V).eventually (eventually_ge_atTop u)))

theorem startIdx_spec (V : ControlledPathVariations X J) (u : ℝ) :
    ∀ q, startIdx V u ≤ q → u ≤ startOf V q :=
  Classical.choose_spec (eventually_atTop.1 ((tendsto_startOf V).eventually
    (eventually_ge_atTop u)))

/-- The paths of the tail that have started before `u`. -/
def pathsBefore (V : ControlledPathVariations X J) (first : ℕ) (u : ℝ) : Finset ℕ :=
  (Finset.range (startIdx V u)).filter (fun q => first ≤ q ∧ startOf V q < u)

theorem mem_pathsBefore {first q : ℕ} {u : ℝ} (hq : first ≤ q) (hu : startOf V q < u) :
    q ∈ pathsBefore V first u := by
  unfold pathsBefore
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨?_, hq, hu⟩
  by_contra h
  have := startIdx_spec V u q (not_lt.1 h)
  linarith

/-- The largest gap sum among the started paths. -/
def gapSupNN (V : ControlledPathVariations X J) (C : ℝ) (Pw : ℕ) (first : ℕ) (u : ℝ) : ℝ≥0 :=
  (pathsBefore V first u).sup
    (fun q => (⟨gapSum C Pw (V.path q) u, gapSum_nonneg C Pw (V.path q) u⟩ : ℝ≥0))

/-- The largest gap sum among the started paths, as a real number. -/
def gapSup (V : ControlledPathVariations X J) (C : ℝ) (Pw : ℕ) (first : ℕ) (u : ℝ) : ℝ :=
  (gapSupNN V C Pw first u : ℝ)

theorem gapSup_nonneg (C : ℝ) (Pw : ℕ) (first : ℕ) (u : ℝ) : 0 ≤ gapSup V C Pw first u :=
  NNReal.coe_nonneg _

theorem le_gapSup {C : ℝ} {Pw : ℕ} {first q : ℕ} {u : ℝ} (hq : first ≤ q)
    (hu : startOf V q < u) : gapSum C Pw (V.path q) u ≤ gapSup V C Pw first u := by
  unfold gapSup gapSupNN
  have := Finset.le_sup (f := fun q => (⟨gapSum C Pw (V.path q) u,
    gapSum_nonneg C Pw (V.path q) u⟩ : ℝ≥0)) (mem_pathsBefore hq hu)
  exact_mod_cast this

/-- The largest gap sum tends to zero. -/
theorem tendsto_gapSup (U : UniformPathEstimates V N) {C : ℝ} (hC : 0 ≤ C) (Pw : ℕ)
    {first : ℕ} (hfirst : U.first ≤ first)
    (hgaps : ∀ M, Tail (startOf V) (fun q u => ∀ i l : Fin m, i < l →
      M ≤ (V.path q).referenceLog i u - (V.path q).referenceLog l u)) :
    Tendsto (gapSup V C Pw first) atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun u => lt_of_lt_of_le ha (gapSup_nonneg C Pw first u),
    fun a ha => ?_⟩
  set c := (Fintype.card (Fin m × Fin m) : ℝ) with hc
  set η := a / (2 * (c + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hcη : (c + 1) * η < a := by
    rw [hη]
    have hc0 : 0 ≤ c := by positivity
    have : (c + 1) * (a / (2 * (c + 1))) = a / 2 := by field_simp
    rw [this]; linarith
  -- a threshold for the gap ratios
  have hlim := (continuous_abs.tendsto (0 : ℝ)).comp (tendsto_gapRatio hC Pw)
  simp only [Function.comp_def, abs_zero] at hlim
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hlim.eventually (ge_mem_nhds hη0))
  obtain ⟨q2, hq2⟩ := hgaps M
  -- the finitely many early paths
  have hearly : ∀ᶠ u in atTop, ∀ q ∈ Finset.Ico first q2, gapSum C Pw (V.path q) u ≤ η := by
    rw [Filter.eventually_all_finset]
    intro q hq
    have hq1 : U.first ≤ q := hfirst.trans (Finset.mem_Ico.1 hq).1
    exact (tendsto_gapSum (U.estimate q hq1) hC Pw).eventually (ge_mem_nhds hη0)
  filter_upwards [hearly] with u hu
  have hsup : gapSup V C Pw first u ≤ (c + 1) * η := by
    have hc0 : (0 : ℝ) ≤ (c + 1) * η := by positivity
    have key : gapSupNN V C Pw first u ≤ ⟨(c + 1) * η, hc0⟩ := by
      apply Finset.sup_le
      intro q hq
      apply Subtype.mk_le_mk.2
      show gapSum C Pw (V.path q) u ≤ (c + 1) * η
      unfold pathsBefore at hq
      rw [Finset.mem_filter] at hq
      obtain ⟨-, hfq, hsq⟩ := hq
      by_cases h2 : q2 ≤ q
      · have := gapSum_le_of_gaps hη0.le (fun G hG => hM G hG) (hq2 q h2 u hsq)
        rw [← hc] at this; nlinarith
      · have := hu q (Finset.mem_Ico.2 ⟨hfq, not_le.1 h2⟩)
        have hc0' : 0 ≤ c := by positivity
        nlinarith
    exact NNReal.coe_le_coe.2 key
  linarith

end Hilbert16.PackageProofs.UniformContours
