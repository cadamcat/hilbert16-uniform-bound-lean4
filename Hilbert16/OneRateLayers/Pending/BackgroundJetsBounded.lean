import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
/-!
# Jets of the chart backgrounds are bounded on a ball
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/- Proof sketch. `G l x := E.background (complexOrdinaryPart x) l` is holomorphic on
`V := {x | complexOrdinaryPart x ∈ ball b (2ρ)}` (`E.background_analytic`, composition with the continuous
linear `complexOrdinaryPart`). By induction on the word, `complexIndependentJet w (G l)` is analytic on `V`
(each step is `fderiv ℝ` of an analytic function applied to a constant vector; `AnalyticOnNhd.fderiv` after
`restrictScalars`), hence continuous on `V`. It depends on `x` only through `complexOrdinaryPart x`
(the ordinary map is a projection; write the jet as `H ∘ complexOrdinaryPart` with `H` the jet of
`E.background · l` in the ordinary directions and zero in the free ones), so its supremum over
`{x | complexOrdinaryPart x ∈ ball b ρ}` is its supremum over the compact `closedBall b ρ ⊆ ball b (2ρ)`
(`ProperSpace`, `IsCompact.exists_bound_of_continuousOn`). Take the maximum over the finitely many `l` and
`w ∈ words`. -/
private def backgroundOrdCLM (n k : ℕ) :
    ComplexSpace (n + k) →L[ℂ] ComplexSpace n :=
  ContinuousLinearMap.pi fun j =>
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + k) => ℂ)
      (Fin.castAdd k j)

private def backgroundOrdRCLM (n k : ℕ) :
    ComplexSpace (n + k) →L[ℝ] ComplexSpace n :=
  (backgroundOrdCLM n k).restrictScalars ℝ

private theorem backgroundOrdRCLM_apply {n k : ℕ} (x : ComplexSpace (n + k)) :
    backgroundOrdRCLM n k x = complexOrdinaryPart x := by
  ext j
  simp only [backgroundOrdRCLM, complexOrdinaryPart,
    ContinuousLinearMap.coe_restrictScalars', backgroundOrdCLM,
    ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply]

private theorem backgroundOrdRCLM_pi_single_castAdd {n k : ℕ}
    (i : Fin n) (c : ℂ) :
    backgroundOrdRCLM n k
        (Pi.single (Fin.castAdd k i) c : ComplexSpace (n + k)) =
      (Pi.single i c : ComplexSpace n) := by
  ext j
  simp only [backgroundOrdRCLM, backgroundOrdCLM,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.proj_apply]
  by_cases hj : j = i
  · subst hj
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · have hne : Fin.castAdd k j ≠ Fin.castAdd k i := by
      intro h
      exact hj (Fin.castAdd_inj.mp h)
    rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hj]

private theorem backgroundOrdRCLM_pi_single_natAdd {n k : ℕ}
    (i : Fin k) (c : ℂ) :
    backgroundOrdRCLM n k
        (Pi.single (Fin.natAdd n i) c : ComplexSpace (n + k)) = 0 := by
  funext j
  simp only [backgroundOrdRCLM, backgroundOrdCLM,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.proj_apply, Pi.zero_apply]
  have hne : Fin.castAdd k j ≠ Fin.natAdd n i := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  rw [Pi.single_eq_of_ne hne]

private theorem background_exists_factor_step {n k : ℕ}
    {U : Set (ComplexSpace n)} (hU : IsOpen U)
    {F : ComplexSpace (n + k) → ℂ} {G : ComplexSpace n → ℂ}
    (hG : AnalyticOnNhd ℝ G U)
    (hF : ∀ x : ComplexSpace (n + k), complexOrdinaryPart x ∈ U →
      F x = G (complexOrdinaryPart x))
    (j : Fin (n + k)) (im : Bool) :
    ∃ G' : ComplexSpace n → ℂ, AnalyticOnNhd ℝ G' U ∧
      ∀ x : ComplexSpace (n + k), complexOrdinaryPart x ∈ U →
        fderiv ℝ F x (Pi.single j (if im then Complex.I else 1)) =
          G' (complexOrdinaryPart x) := by
  have hP : ∀ y : ComplexSpace (n + k),
      backgroundOrdRCLM n k y = complexOrdinaryPart y :=
    backgroundOrdRCLM_apply
  refine Fin.addCases (motive := fun j =>
      ∃ G' : ComplexSpace n → ℂ, AnalyticOnNhd ℝ G' U ∧
        ∀ x : ComplexSpace (n + k), complexOrdinaryPart x ∈ U →
          fderiv ℝ F x (Pi.single j (if im then Complex.I else 1)) =
            G' (complexOrdinaryPart x)) ?_ ?_ j
  · intro i
    refine ⟨fun z => fderiv ℝ G z (Pi.single i (if im then Complex.I else 1)), ?_, ?_⟩
    · have hd : AnalyticOnNhd ℝ (fderiv ℝ G) U := hG.fderiv_of_isOpen hU
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
        (ContinuousLinearMap.apply ℝ ℂ
          (Pi.single i (if im then Complex.I else 1))).comp_analyticOnNhd hd
    · intro x hx
      have hxU : complexOrdinaryPart ⁻¹' U ∈ 𝓝 x :=
        (hU.preimage (backgroundOrdRCLM n k).continuous).mem_nhds hx
      have heq : F =ᶠ[𝓝 x]
          fun y => G (complexOrdinaryPart y) :=
        Filter.eventually_of_mem hxU fun y hy => hF y hy
      have hchain : fderiv ℝ (fun y => G (complexOrdinaryPart y)) x =
          (fderiv ℝ G (complexOrdinaryPart x)).comp
            (backgroundOrdRCLM n k) := by
        have hgd : DifferentiableAt ℝ G (complexOrdinaryPart x) :=
          (hG (complexOrdinaryPart x) hx).differentiableAt
        have h1 : HasFDerivAt (fun y => G (backgroundOrdRCLM n k y))
            ((fderiv ℝ G (backgroundOrdRCLM n k x)).comp
              (backgroundOrdRCLM n k)) x :=
          hgd.hasFDerivAt.comp x (backgroundOrdRCLM n k).hasFDerivAt
        simpa only [hP] using h1.fderiv
      simp only [heq.fderiv_eq, hchain, ContinuousLinearMap.comp_apply,
        backgroundOrdRCLM_pi_single_castAdd]
  · intro i
    refine ⟨0, analyticOnNhd_const, ?_⟩
    intro x hx
    have hxU : complexOrdinaryPart ⁻¹' U ∈ 𝓝 x :=
      (hU.preimage (backgroundOrdRCLM n k).continuous).mem_nhds hx
    have heq : F =ᶠ[𝓝 x]
        fun y => G (complexOrdinaryPart y) :=
      Filter.eventually_of_mem hxU fun y hy => hF y hy
    have hchain : fderiv ℝ (fun y => G (complexOrdinaryPart y)) x =
        (fderiv ℝ G (complexOrdinaryPart x)).comp
          (backgroundOrdRCLM n k) := by
      have hgd : DifferentiableAt ℝ G (complexOrdinaryPart x) :=
        (hG (complexOrdinaryPart x) hx).differentiableAt
      have h1 : HasFDerivAt (fun y => G (backgroundOrdRCLM n k y))
          ((fderiv ℝ G (backgroundOrdRCLM n k x)).comp
            (backgroundOrdRCLM n k)) x :=
        hgd.hasFDerivAt.comp x (backgroundOrdRCLM n k).hasFDerivAt
      simpa only [hP] using h1.fderiv
    simp only [heq.fderiv_eq, hchain, ContinuousLinearMap.comp_apply,
      backgroundOrdRCLM_pi_single_natAdd, map_zero, Pi.zero_apply]

private theorem single_background_jet_bounded (E : FlagChartExtension C) (l : Fin m)
    {K : Set (ComplexSpace n)} (hK : IsCompact K) (hKE : K ⊆ E.domain)
    (word : List (ComplexDerivativeSlot (n + k))) :
    ∃ M : ℝ, ∀ x : ComplexSpace (n + k), complexOrdinaryPart x ∈ K →
      ‖complexIndependentJet word
        (fun y => E.background (complexOrdinaryPart y) l) x‖ ≤ M := by
  have hmain : ∀ word : List (ComplexDerivativeSlot (n + k)),
      ∃ G : ComplexSpace n → ℂ, AnalyticOnNhd ℝ G E.domain ∧
        ∀ x : ComplexSpace (n + k), complexOrdinaryPart x ∈ E.domain →
          complexIndependentJet word
            (fun y => E.background (complexOrdinaryPart y) l) x =
              G (complexOrdinaryPart x) := by
    intro word
    induction word with
    | nil =>
      exact ⟨fun w => E.background w l,
        AnalyticOnNhd.restrictScalars (𝕜 := ℝ) (E.background_analytic l),
        fun x _ => rfl⟩
    | cons s rest ih =>
      obtain ⟨j, im⟩ := s
      obtain ⟨G, hG, hGj⟩ := ih
      obtain ⟨G', hG', hG'j⟩ := background_exists_factor_step
        (U := E.domain) E.domain_open hG
        (F := fun y => complexIndependentJet rest
          (fun z => E.background (complexOrdinaryPart z) l) y) (G := G) hGj j im
      exact ⟨G', hG', fun x hx => by
        simpa only [complexIndependentJet] using hG'j x hx⟩
  obtain ⟨G, hG, hGj⟩ := hmain word
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hG.continuousOn.mono hKE)
  exact ⟨M, fun x hx => by rw [hGj x (hKE hx)]; exact hM _ hx⟩

/-- The independent jets of the chart backgrounds are bounded on the ordinary ball of radius `ρ` when the
doubled ball lies in the chart domain. -/
theorem exists_background_jets_bound (E : FlagChartExtension C) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : Metric.ball (fun j => (b j : ℂ)) (2 * ρ) ⊆ E.domain)
    (words : Finset (List (ComplexDerivativeSlot (n + k)))) :
    ∃ M : ℝ, ∀ l, ∀ w ∈ words, ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ Metric.ball (fun j => (b j : ℂ)) ρ →
        ‖complexIndependentJet w (fun y => E.background (complexOrdinaryPart y) l) x‖ ≤ M := by
  have hK_sub : Metric.closedBall (fun j => (b j : ℂ)) ρ ⊆ E.domain := by
    intro z hz
    have hdist : dist z (fun j => (b j : ℂ)) ≤ ρ := Metric.mem_closedBall.mp hz
    have hlt : dist z (fun j => (b j : ℂ)) < 2 * ρ := by linarith
    exact hball (Metric.mem_ball.mpr hlt)
  have hK_cpt : IsCompact (Metric.closedBall (fun j => (b j : ℂ)) ρ) :=
    isCompact_closedBall _ _
  have hpairs : ∀ pairs : Finset (Fin m × List (ComplexDerivativeSlot (n + k))),
      pairs ⊆ (Finset.univ : Finset (Fin m)).product words →
      ∃ B : ℝ, ∀ q ∈ pairs, ∀ x : ComplexSpace (n + k),
        complexOrdinaryPart x ∈ Metric.ball (fun j => (b j : ℂ)) ρ →
        ‖complexIndependentJet q.2
          (fun y => E.background (complexOrdinaryPart y) q.1) x‖ ≤ B := by
    intro pairs hpairs
    induction pairs using Finset.induction_on with
    | empty =>
        refine ⟨0, ?_⟩
        intro q hq
        simp at hq
    | @insert q pairs hqNot ih =>
        obtain ⟨B₀, hB₀bound⟩ := ih (fun r hr => hpairs (Finset.mem_insert_of_mem hr))
        have hq_mem := hpairs (Finset.mem_insert_self _ _)
        obtain ⟨M, hM⟩ := single_background_jet_bounded E q.1 hK_cpt hK_sub q.2
        let B := max M B₀
        refine ⟨B, ?_⟩
        intro r hr x hx
        have hxK : complexOrdinaryPart x ∈ Metric.closedBall (fun j => (b j : ℂ)) ρ :=
          Metric.ball_subset_closedBall hx
        rcases Finset.mem_insert.mp hr with heq | hrTail
        · subst r
          exact (hM x hxK).trans (le_max_left _ _)
        · exact (hB₀bound r hrTail x hx).trans (le_max_right _ _)
  obtain ⟨M, hM⟩ := hpairs ((Finset.univ : Finset (Fin m)).product words) (fun _ h => h)
  refine ⟨M, ?_⟩
  intro l w hw x hx
  exact hM (l, w) (Finset.mem_product.mpr ⟨Finset.mem_univ l, hw⟩) x hx

end Hilbert16.OneRateLayers
