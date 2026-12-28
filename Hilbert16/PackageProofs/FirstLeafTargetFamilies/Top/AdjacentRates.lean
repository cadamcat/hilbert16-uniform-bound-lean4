import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.CurrentScaleDecay
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FiniteSensitivity
/-!
# Uniform adjacent rate comparison on whole owning fringes

The original background-fringe estimate passes through the finite
triangular logarithms. The buffered current scale absorbs its fixed
exponential sensitivity loss, with one threshold for the controlled family.
Source: 03-separation.tex:1316–1326,1335–1355.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Hilbert16.Blueprint Set Filter
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}

/-- Existing logarithm and gap comparisons give ordered reference values
and a small common angular error on one family threshold. -/
theorem leaf_geometry_threshold (A : ControlledPacketTests F b R ι) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign p z, z ∈ ((A.test i).geometry.room sign p).domain →
        H.Ready (A.test i).path z.re →
        Antitone (fun l => (A.test i).path.referenceLog l z.re) ∧
        (A.test i).geometry.error.value z.re ≤ 1 := by
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    ((tendsto_order.mp A.geometry_error.tends_zero).2 1 (by norm_num))
  let H : RateThreshold m := ⟨A.threshold.comparisons.map
    (fun e => (e.1, max (Real.exp U) 0))⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
    exact ⟨t, ht, rfl⟩
  · intro i sign p z hz hready
    have hval : ∀ e ∈ A.threshold.comparisons,
        max (Real.exp U) 0 ≤ e.1.eval (A.test i).path z.re :=
      fun e he => hready _ (List.mem_map.mpr ⟨e, he, rfl⟩)
    have horder : Antitone (fun l => (A.test i).path.referenceLog l z.re) := by
      intro l r hlr
      rcases eq_or_lt_of_le hlr with rfl | hlt
      · exact le_rfl
      · obtain ⟨e, he, hexpr⟩ := A.gap_comparisons l r hlt
        have hv := (le_max_right (Real.exp U) 0).trans (hval e he)
        rw [hexpr] at hv
        change 0 ≤ (A.test i).path.referenceLog l z.re +
          -1 * (A.test i).path.referenceLog r z.re at hv
        linarith
    have hstart : (A.test i).path.start < z.re :=
      (A.test i).geometry.path_start.trans_lt (by
        simpa only [(A.test i).geometry.common_start] using hz.1)
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons (A.test i).path.smallestNode
    have hsmall := (le_max_left (Real.exp U) 0).trans (hval e he)
    rw [hexpr] at hsmall
    change Real.exp U ≤ (A.test i).path.referenceLog (A.test i).path.smallestNode z.re at hsmall
    rw [(A.test i).path.smallest_log z.re hstart] at hsmall
    exact ⟨horder, (A.geometry_error_bound i z.re ((A.test i).cut_le_re_of_mem_room hz)).trans
      (hU z.re (Real.exp_le_exp.mp hsmall)).le⟩

/-- Adjacent later rates differ by the original fringe precision, up to
one fixed logarithmic exponential loss. The estimate is on all members,
both signs and all nonterminal owning fringes at once. -/
theorem leaf_adjacent_rate_estimate (B : UniformPacketBounds A E) :
    ∃ D : ℝ, 0 < D ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign p (hp : p.val + 1 < m) l z,
        p < l → z ∈ ((A.test i).geometry.room sign p).fringe →
        H.Ready (A.test i).path z.re →
        ‖((A.test i).geometry.determination sign p).logarithm l z -
          ((A.test i).geometry.determination sign ⟨p.val + 1, hp⟩).logarithm l z‖ ≤
          B.constant * Real.exp (D * (A.test i).path.referenceLog p z.re -
            B.fringePrecision * (((A.test i).geometry.determination sign p).scale p z).re) ∧
        ‖((A.test i).geometry.determination sign p).scale l z -
          ((A.test i).geometry.determination sign ⟨p.val + 1, hp⟩).scale l z‖ ≤
          B.constant * Real.exp (D * (A.test i).path.referenceLog p z.re -
            B.fringePrecision * (((A.test i).geometry.determination sign p).scale p z).re) := by
  obtain ⟨D, hD, hsensitivity⟩ := leaf_band_difference_multiplier F
  obtain ⟨H₀, hH₀, hgeometry⟩ := leaf_geometry_threshold A
  let H : RateThreshold m := ⟨H₀.comparisons ++ B.threshold.comparisons⟩
  refine ⟨D, hD, H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hH₀ e he
    · exact B.threshold_expressions e he
  · intro i sign p hp l z hpl hz hready
    let next : Fin m := ⟨p.val + 1, hp⟩
    have hpn : p ≤ next := by change p.val ≤ p.val + 1; omega
    have hnl : next ≤ l := by change p.val + 1 ≤ l.val; exact hpl
    have hz' := (A.test i).geometry.fringe_overlap sign p hp hz
    obtain ⟨horder, herr⟩ := hgeometry i sign p z hz.1
      (fun e he => hready e (List.mem_append_left _ he))
    have hbready : B.threshold.Ready (A.test i).path z.re :=
      fun e he => hready e (List.mem_append_right _ he)
    let K := B.constant * Real.exp (-B.fringePrecision *
      (((A.test i).geometry.determination sign p).scale p z).re)
    have hbackground : ∀ r : Fin m, l ≤ r →
        ‖((A.test i).geometry.determination sign p).background z r -
          ((A.test i).geometry.determination sign next).background z r‖ ≤ K := by
      intro r _
      have h := B.background_fringe i sign p hp r z hz hbready
      rwa [(E i).background_identity sign p r z hz.1,
        (E i).background_identity sign next r z hz'] at h
    obtain ⟨hlog, hscale⟩ := hsensitivity (A.test i).path (A.test i).geometry
      sign sign p next next l l z K hz.1 hz' hpn le_rfl
      (by change p.val + 1 ≤ l.val + 1; omega) le_rfl horder herr
      (mul_nonneg B.constant_positive.le (Real.exp_pos _).le) hbackground
    have hmult : Real.exp (D * (A.test i).path.referenceLog next z.re) * K ≤
        B.constant * Real.exp (D * (A.test i).path.referenceLog p z.re -
          B.fringePrecision * (((A.test i).geometry.determination sign p).scale p z).re) := by
      calc
        _ ≤ Real.exp (D * (A.test i).path.referenceLog p z.re) * K :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (horder hpn) hD.le))
              (mul_nonneg B.constant_positive.le (Real.exp_pos _).le)
        _ = _ := by dsimp only [K]; rw [sub_eq_add_neg, Real.exp_add, neg_mul]; ring
    exact ⟨hlog.trans hmult, (hscale hnl).trans hmult⟩

/-- Every fixed accuracy for all later logarithms and scales is attained
at one common threshold on the entire original owning fringes. -/
theorem leaf_adjacent_rates_convergence (B : UniformPacketBounds A E)
    (η : ℝ) (hη : 0 < η) : ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign p (hp : p.val + 1 < m) l z,
        p < l → z ∈ ((A.test i).geometry.room sign p).fringe →
        H.Ready (A.test i).path z.re →
        ‖((A.test i).geometry.determination sign p).logarithm l z -
          ((A.test i).geometry.determination sign ⟨p.val + 1, hp⟩).logarithm l z‖ ≤ η ∧
        ‖((A.test i).geometry.determination sign p).scale l z -
          ((A.test i).geometry.determination sign ⟨p.val + 1, hp⟩).scale l z‖ ≤ η := by
  obtain ⟨D, hD, H₀, hH₀, hestimate⟩ := leaf_adjacent_rate_estimate B
  obtain ⟨H₁, hH₁, hdecay⟩ := leaf_current_scale_weighted_exponential_decay A
    B.fringePrecision B.fringePrecision_positive D hD.le B.constant B.constant_positive.le η hη
  let H : RateThreshold m := ⟨H₀.comparisons ++ H₁.comparisons⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hH₀ e he
    · exact hH₁ e he
  · intro i sign p hp l z hpl hz hready
    obtain ⟨hlog, hscale⟩ := hestimate i sign p hp l z hpl hz
      (fun e he => hready e (List.mem_append_left _ he))
    have hsmall := hdecay i sign p z hz.1
      (fun e he => hready e (List.mem_append_right _ he))
    exact ⟨hlog.trans hsmall, hscale.trans hsmall⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
