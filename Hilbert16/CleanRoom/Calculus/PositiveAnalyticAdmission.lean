import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.SmoothJetNorm
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.DiscardedFreeJets
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.Positive.NextZeroPrefixJet
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagCalculus.Positive.UniformPositivePacketBounds
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticBounds
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLossEvent
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwningFamily
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWindow
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The zero-prefix control from the members' positive bounds

On a family on which every member has positive bounds, and whose ordinary tests take their values
on the rooms within a radius of the ordinary point fixed by the operation, the members' zero
prefixes are admitted from the working anchor on, beyond one threshold of the family: at or below
the side of a band they converge to the members' zero estimates; on the fringe of a band the next
zero prefix differs from the current one by an exponentially small amount; at the last depth they
are the members' zero coefficients. Their jets of positive length are bounded there: ordinary
words by the positive bounds, free words by the decay of the earliest free derivative or, past
its node, because the raw does not depend on that coordinate, and at the last depth by the jets of
the coefficients on a closed ball.
Source: `04-calculus.tex:46–77,95–109,197–205,540–605,623–640`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Metric Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open scoped BigOperators Topology

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}

/-! ## Derivative words -/

/-- A derivative word differentiates only ordinary coordinates, or it has an earliest
differentiated free scale. -/
theorem ordinary_or_earliestFree (w : List (ComplexDerivativeSlot (n + k))) :
    OrdinaryDerivativeWord w ∨ ∃ l : Fin k, EarliestFreeDerivative (F := F) w l := by
  classical
  by_cases hfree : ∃ l : Fin k, ∃ im, (Fin.natAdd n l, im) ∈ w
  · let S : Finset (Fin k) := Finset.univ.filter fun l => ∃ im, (Fin.natAdd n l, im) ∈ w
    have hS : S.Nonempty := by
      obtain ⟨l, hl⟩ := hfree
      exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩⟩
    obtain ⟨l, hlS, hmin⟩ := S.exists_min_image (fun l => F.freeNode l) hS
    exact Or.inr ⟨l, (Finset.mem_filter.mp hlS).2, fun r im hr =>
      hmin r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, im, hr⟩)⟩
  · refine Or.inl fun slot hslot => ?_
    by_contra hge
    push_neg at hge
    have hlt : slot.1.val - n < k := by have := slot.1.isLt; omega
    apply hfree
    refine ⟨⟨slot.1.val - n, hlt⟩, slot.2, ?_⟩
    have hs : Fin.natAdd n (⟨slot.1.val - n, hlt⟩ : Fin k) = slot.1 :=
      Fin.ext (show n + (slot.1.val - n) = slot.1.val by omega)
    rw [hs]
    exact hslot

/-! ## Jets of functions of the ordinary coordinates -/

/-- The projection to the ordinary coordinates. -/
def ordinaryProjection (n k : ℕ) : ComplexSpace (n + k) →L[ℝ] ComplexSpace n :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Fin.castAdd k j)

theorem ordinaryProjection_apply (x : ComplexSpace (n + k)) :
    ordinaryProjection n k x = fun j => x (Fin.castAdd k j) := rfl

theorem input_castAdd {R : PacketRequest m n k b} (T : PacketTest F n b R) (z : ℂ) :
    (fun j => T.input z (Fin.castAdd k j)) = T.ordinary.value z := by
  funext j
  simp [PacketTest.input]

theorem ordinaryProjection_input {R : PacketRequest m n k b} (T : PacketTest F n b R) (z : ℂ) :
    ordinaryProjection n k (T.input z) = T.ordinary.value z :=
  input_castAdd T z

/-- The independent jets through order `r` of an analytic function of the ordinary coordinates
have one bound at the points whose ordinary coordinates lie in a closed ball inside its domain. -/
theorem exists_projection_jet_bound {g : ComplexSpace n → ℂ} {U : Set (ComplexSpace n)}
    (hU : IsOpen U) (hg : AnalyticOnNhd ℂ g U) {c : ComplexSpace n} {δ : ℝ}
    (hsub : closedBall c δ ⊆ U) (r : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ComplexSpace (n + k), ordinaryProjection n k x ∈ closedBall c δ →
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ r →
        ‖complexIndependentJet w (g ∘ ordinaryProjection n k) x‖ ≤ M := by
  set L := ordinaryProjection n k
  have hgC : ContDiffOn ℂ (⊤ : ℕ∞) g U := hg.contDiffOn hU.uniqueDiffOn
  have hgR : ContDiffOn ℝ (⊤ : ℕ∞) g U := hgC.restrict_scalars ℝ
  have hcont : ContinuousOn (fun y (a : Fin (r + 1)) => ‖iteratedFDerivWithin ℝ a.val g U y‖) U :=
    continuousOn_pi.mpr fun a =>
      (hgR.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hU.uniqueDiffOn).norm
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall c δ).exists_bound_of_continuousOn (hcont.mono hsub)
  refine ⟨max M₀ 0 * max 1 ‖L‖ ^ r, by positivity, ?_⟩
  intro x hx w hw
  have hxU : L x ∈ U := hsub hx
  have hV : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) (g ∘ L) (L ⁻¹' U) := hgR.comp_continuousLinearMap L
  have hbound : ‖iteratedFDerivWithin ℝ w.length g U (L x)‖ ≤ max M₀ 0 := by
    have h1 := (norm_le_pi_norm (fun a : Fin (r + 1) => ‖iteratedFDerivWithin ℝ a.val g U (L x)‖)
      ⟨w.length, by omega⟩).trans (hM₀ (L x) hx)
    simp only [norm_norm] at h1
    exact h1.trans (le_max_left _ _)
  calc ‖complexIndependentJet w (g ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ w.length (g ∘ L) x‖ :=
        Hilbert16.AdditiveA.complexIndependentJet_norm_le_iteratedFDeriv hV hf hxU w
    _ = ‖iteratedFDerivWithin ℝ w.length (g ∘ L) (L ⁻¹' U) x‖ := by
        rw [iteratedFDerivWithin_of_isOpen _ hV hxU]
    _ = ‖(iteratedFDerivWithin ℝ w.length g U (L x)).compContinuousLinearMap fun _ => L‖ := by
        rw [L.iteratedFDerivWithin_comp_right hgR hU.uniqueDiffOn hV.uniqueDiffOn hxU
          (by exact_mod_cast le_top)]
    _ ≤ ‖iteratedFDerivWithin ℝ w.length g U (L x)‖ * ∏ _i : Fin w.length, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ max M₀ 0 * max 1 ‖L‖ ^ r := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact mul_le_mul hbound ((pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
          (pow_le_pow_right₀ (le_max_left _ _) hw)) (by positivity) (le_max_right _ _)

/-! ## The admission radius of the operation -/

/-- A closed ball about the limiting tuple inside the domain of the operation, and a closed ball
about the ordinary point inside the domains of the members' zero coefficients, on which these agree
with the members' zero estimates and the tuple of zero estimates lies within a quarter of the
first radius of the limiting tuple. -/
theorem exists_admission (H : RegularOperation A B) :
    ∃ ρ δ : ℝ, 0 < ρ ∧ 0 < δ ∧
      closedBall (ordinaryLimitTuple B (fun j => (b j : ℂ))) ρ ⊆ H.domain ∧
      (∀ e sign, closedBall (fun j => (b j : ℂ)) δ ⊆ ((A.core e).coefficient sign 0).domain) ∧
      ∀ x : ComplexSpace n, dist x (fun j => (b j : ℂ)) ≤ δ →
        dist (ordinaryLimitTuple B x) (ordinaryLimitTuple B (fun j => (b j : ℂ))) < ρ / 4 ∧
        ∀ e sign, ((A.core e).coefficient sign 0).value x = (B e).zero.value x := by
  classical
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp H.domain_open _ H.limiting_tuple
  have htuple : ContinuousAt (ordinaryLimitTuple B) (fun j => (b j : ℂ)) :=
    continuousAt_pi.2 fun i =>
      ((B i).zero.analytic _ (B i).zero.contains_germ).continuousAt
  obtain ⟨δ₁, hδ₁, hnear⟩ := Metric.continuousAt_iff.mp htuple (ε / 16) (by positivity)
  have hev : ∀ᶠ x in 𝓝 (fun j => (b j : ℂ)), ∀ p : Fin s × Bool,
      x ∈ ((A.core p.1).coefficient p.2 0).domain ∧
        ((A.core p.1).coefficient p.2 0).value x = (B p.1).zero.value x := by
    refine Filter.eventually_all.2 fun p => ?_
    filter_upwards [((A.core p.1).coefficient p.2 0).domain_open.mem_nhds
      ((A.core p.1).coefficient p.2 0).contains_germ, zero_eventuallyEq (B := B) p.2 p.1]
      with x hx hxe
    exact ⟨hx, hxe.symm⟩
  obtain ⟨δ₂, hδ₂, hδ₂'⟩ := Metric.eventually_nhds_iff.mp hev
  have hmin := lt_min hδ₁ hδ₂
  have hm1 := min_le_left δ₁ δ₂
  have hm2 := min_le_right δ₁ δ₂
  refine ⟨ε / 2, min δ₁ δ₂ / 2, by positivity, by positivity, ?_, ?_, ?_⟩
  · intro y hy
    exact hball (mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hy) (by linarith)))
  · intro e sign x hx
    have hx' : dist x (fun j => (b j : ℂ)) < δ₂ :=
      lt_of_le_of_lt (mem_closedBall.mp hx) (by linarith)
    exact (hδ₂' hx' (e, sign)).1
  · intro x hx
    have hx1 : dist x (fun j => (b j : ℂ)) < δ₁ := lt_of_le_of_lt hx (by linarith)
    have hx2 : dist x (fun j => (b j : ℂ)) < δ₂ := lt_of_le_of_lt hx (by linarith)
    refine ⟨?_, fun e sign => (hδ₂' hx2 (e, sign)).2⟩
    have := hnear hx1
    linarith

/-! ## The zero-prefix control on a family with positive bounds -/

section Positive

variable (H : RegularOperation A B) {O : PacketRequest m n k b} {ι : Type}
  (fam : ControlledPacketTests F b O ι) (Em : ∀ i e, PacketEvaluation (A.core e) (fam.test i))
  (P : ∀ e, UniformPositivePacketBounds (A.core e) (B e).zero.value fam (fun i => Em i e))

include P in
set_option maxHeartbeats 1600000 in
/-- **The zero-prefix control from the members' positive bounds.** With all words through `r`
requested, and the ordinary tests on the rooms within the admission radius `δ` of the ordinary
point, there are one threshold of the family and one bound with which, from the working anchor
on, the members' zero-prefix tuple is within half the first admission radius of the limiting tuple
wherever it is read, with its jets of positive length through `r` bounded. -/
theorem positive_zeroPrefixControl {r : ℕ}
    (hwords : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ r → w ∈ O.derivatives)
    {ρ δ : ℝ} (hρ : 0 < ρ)
    (hdom : ∀ e sign, closedBall (fun j => (b j : ℂ)) δ ⊆ ((A.core e).coefficient sign 0).domain)
    (hnear : ∀ x : ComplexSpace n, dist x (fun j => (b j : ℂ)) ≤ δ →
      dist (ordinaryLimitTuple B x) (ordinaryLimitTuple B (fun j => (b j : ℂ))) < ρ / 4 ∧
      ∀ e sign, ((A.core e).coefficient sign 0).value x = (B e).zero.value x)
    (hord : ∀ i sign j z, z ∈ ((fam.test i).geometry.room sign j).domain →
      dist ((fam.test i).ordinary.value z) (fun j => (b j : ℂ)) ≤ δ) :
    ∃ (Hp : RateThreshold m) (M : ℝ), 1 ≤ M ∧
      (∀ c ∈ Hp.comparisons, ∃ t ∈ fam.threshold.comparisons, c.1 = t.1) ∧
      ∀ i sign (d : Fin (m + 1)) z, (fam.test i).workingAnchor ≤ z.re →
        Hp.Ready (fam.test i).path z.re → ZeroPrefixReadAt (fam.test i) (Em i) sign d z →
        dist (fun e => ((Em i e).raw sign ⟨d, 0⟩).jet [] z)
            (ordinaryLimitTuple B (fun j => (b j : ℂ))) ≤ ρ / 2 ∧
          ∀ e (w : List (ComplexDerivativeSlot (n + k))), 1 ≤ w.length → w.length ≤ r →
            ‖((Em i e).raw sign ⟨d, 0⟩).jet w z‖ ≤ M := by
  classical
  have h0 : ([] : List (ComplexDerivativeSlot (n + k))) ∈ O.derivatives := hwords [] (Nat.zero_le _)
  -- convergence of the zero prefixes to the zero estimates
  have hconv : ∀ e, ∃ Hc : RateThreshold m,
      (∀ c ∈ Hc.comparisons, ∃ t ∈ fam.threshold.comparisons, c.1 = t.1) ∧
      ∀ i sign j z, z ∈ usablePacketBand (fam.test i) sign j →
        (fam.test i).workingAnchor ≤ z.re → Hc.Ready (fam.test i).path z.re →
        ‖((Em i e).raw sign ⟨j.castSucc, 0⟩).jet [] z -
          (B e).zero.value ((fam.test i).ordinary.value z)‖ ≤ ρ / 8 := by
    intro e
    obtain ⟨Hc, hHc, hc⟩ := (P e).ordinary_convergence [] h0 (by simp [OrdinaryDerivativeWord])
      (ρ / 8) (by positivity)
    refine ⟨Hc, hHc, fun i sign j z hz ha hr => ?_⟩
    simpa [complexIndependentJet, ordinaryCoefficientExtension, PacketTest.input] using
      hc i sign j z hz ha hr
  choose Hc hHc hc using hconv
  -- decay of the free derivatives before their node
  have hfree : ∀ (e : Fin s) (w : List (ComplexDerivativeSlot (n + k))) (l : Fin k),
      ∃ Hf : RateThreshold m,
      (∀ c ∈ Hf.comparisons, ∃ t ∈ fam.threshold.comparisons, c.1 = t.1) ∧
      (w ∈ O.derivatives → EarliestFreeDerivative (F := F) w l →
        ∀ i sign j, j ≤ F.freeNode l → ∀ z, z ∈ usablePacketBand (fam.test i) sign j →
          (fam.test i).workingAnchor ≤ z.re → Hf.Ready (fam.test i).path z.re →
          ‖((Em i e).raw sign ⟨j.castSucc, 0⟩).jet w z‖ ≤ 1) := by
    intro e w l
    by_cases hw : w ∈ O.derivatives ∧ EarliestFreeDerivative (F := F) w l
    · obtain ⟨Hf, hHf, hf⟩ := (P e).free_decay w hw.1 l hw.2 0 1 one_pos
      refine ⟨Hf, hHf, fun _ _ i sign j hj z hz ha hr => ?_⟩
      simpa using hf i sign j hj z hz ha hr
    · exact ⟨⟨[]⟩, fun c hc => by simp at hc, fun h1 h2 => absurd ⟨h1, h2⟩ hw⟩
  choose Hf hHf hf using hfree
  -- large scales make the adjacent differences small
  have hsmall : ∀ e, ∀ᶠ T in atTop,
      (P e).constant * Real.exp (-(P e).precision * T) ≤ min (ρ / 8) 1 := by
    intro e
    have h1 : Tendsto (fun T : ℝ => -(P e).precision * T) atTop atBot :=
      Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (P e).precision_positive)
    have ht : Tendsto (fun T : ℝ => (P e).constant * Real.exp (-(P e).precision * T)) atTop
        (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (P e).constant
    exact ht.eventually (ge_mem_nhds (lt_min (by positivity) one_pos))
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (Filter.eventually_all.2 hsmall)
  obtain ⟨Hs, hHs, hs⟩ := exists_scale_threshold fam T₀
  -- the jets of the zero coefficients on the admission ball
  choose Mt hMt0 hMt using fun p : Fin s × Bool =>
    exists_projection_jet_bound (k := k) ((A.core p.1).coefficient p.2 0).domain_open
      ((A.core p.1).coefficient p.2 0).analytic (hdom p.1 p.2) r
  obtain ⟨Mb, hMb1, hMbP⟩ : ∃ Mb : ℝ, 1 ≤ Mb ∧ ∀ e, (P e).constant ≤ Mb :=
    ⟨1 + ∑ e, |(P e).constant|, by linarith [sum_abs_nonneg fun e => (P e).constant],
      fun e => by linarith [le_sum_abs (fun e => (P e).constant) e]⟩
  -- the threshold
  let L : List (RateThreshold m) := Hs :: (List.finRange s).flatMap fun e =>
    (P e).threshold :: Hc e :: (O.derivatives.toList.flatMap fun w => (List.finRange k).map (Hf e w))
  have hblock : ∀ e T, T ∈ ((P e).threshold :: Hc e ::
      (O.derivatives.toList.flatMap fun w => (List.finRange k).map (Hf e w))) → T ∈ L :=
    fun e T hT => List.mem_cons.mpr (Or.inr (List.mem_flatMap.mpr ⟨e, by simp, hT⟩))
  have hrd : ∀ T ∈ L, ∀ i u, (listThreshold L).Ready (fam.test i).path u →
      T.Ready (fam.test i).path u :=
    fun T hT i u hu => ready_of_listThreshold hT hu
  have hrs := hrd Hs (List.mem_cons.mpr (Or.inl rfl))
  have hrP : ∀ e, ∀ i u, (listThreshold L).Ready (fam.test i).path u →
      (P e).threshold.Ready (fam.test i).path u :=
    fun e => hrd _ (hblock e _ (List.mem_cons.mpr (Or.inl rfl)))
  have hrC : ∀ e, ∀ i u, (listThreshold L).Ready (fam.test i).path u →
      (Hc e).Ready (fam.test i).path u :=
    fun e => hrd _ (hblock e _ (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))
  have hrF : ∀ e w, w ∈ O.derivatives → ∀ l, ∀ i u,
      (listThreshold L).Ready (fam.test i).path u → (Hf e w l).Ready (fam.test i).path u :=
    fun e w hw l => hrd _ (hblock e _ (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr
      (List.mem_flatMap.mpr ⟨w, Finset.mem_toList.mpr hw, List.mem_map.mpr ⟨l, by simp, rfl⟩⟩))))))
  have hexpr : ∀ c ∈ (listThreshold L).comparisons,
      ∃ t ∈ fam.threshold.comparisons, c.1 = t.1 := by
    intro c hc
    obtain ⟨T, hT, hcT⟩ := exists_of_mem_listThreshold hc
    rcases List.mem_cons.mp hT with hT | hT
    · rw [hT] at hcT
      exact hHs c hcT
    obtain ⟨e, -, hT⟩ := List.mem_flatMap.mp hT
    rcases List.mem_cons.mp hT with hT | hT
    · rw [hT] at hcT
      exact (P e).threshold_expressions c hcT
    rcases List.mem_cons.mp hT with hT | hT
    · rw [hT] at hcT
      exact hHc e c hcT
    obtain ⟨w, -, hT⟩ := List.mem_flatMap.mp hT
    obtain ⟨l, -, hl⟩ := List.mem_map.mp hT
    rw [← hl] at hcT
    exact hHf e w l c hcT
  -- distances to the limiting tuple
  have hdist_tuple : ∀ (v : ComplexSpace s) (x : ComplexSpace n) (t : ℝ),
      (∀ e, ‖v e - (B e).zero.value x‖ ≤ t) → dist x (fun j => (b j : ℂ)) ≤ δ → 0 ≤ t →
      t ≤ ρ / 4 → dist v (ordinaryLimitTuple B (fun j => (b j : ℂ))) ≤ ρ / 2 := by
    intro v x t hv hx ht0 ht
    have h1 : dist v (ordinaryLimitTuple B x) ≤ t :=
      (dist_pi_le_iff ht0).mpr fun e => by rw [dist_eq_norm]; exact hv e
    have h2 := (hnear x hx).1
    linarith [dist_triangle v (ordinaryLimitTuple B x) (ordinaryLimitTuple B (fun j => (b j : ℂ)))]
  -- at or below the side of a band
  have hband : ∀ i sign (j : Fin m) z, (fam.test i).workingAnchor ≤ z.re →
      (listThreshold L).Ready (fam.test i).path z.re →
      z ∈ ((fam.test i).geometry.room sign j).belowSide →
      (∀ e, z ∈ (Em i e).domain sign ⟨j.castSucc, 0⟩) →
      dist (fun e => ((Em i e).raw sign ⟨j.castSucc, 0⟩).jet [] z)
          (ordinaryLimitTuple B (fun j => (b j : ℂ))) ≤ ρ / 2 ∧
        ∀ e (w : List (ComplexDerivativeSlot (n + k))), 1 ≤ w.length → w.length ≤ r →
          ‖((Em i e).raw sign ⟨j.castSucc, 0⟩).jet w z‖ ≤ Mb := by
    intro i sign j z ha hr hz hdomz
    refine ⟨hdist_tuple _ _ (ρ / 8) (fun e => hc e i sign j z hz ha (hrC e i z.re hr))
      (hord i sign j z hz.1) (by positivity) (by linarith), ?_⟩
    intro e w _ hwr
    have hw := hwords w hwr
    rcases ordinary_or_earliestFree (F := F) w with hordw | ⟨l, hl⟩
    · exact ((P e).ordinary_bound w hw hordw i sign j z hz ha (hrP e i z.re hr)).trans (hMbP e)
    · rcases lt_or_ge (F.freeNode l) j with hlt | hle
      · obtain ⟨im, hmem⟩ := hl.1
        rw [evaluation_jet_discarded_free _ _ ((A.core e).raw_independent sign ⟨j.castSucc, 0⟩)
          ((Em i e).raw sign ⟨j.castSucc, 0⟩) w l im hmem
          (by simp only [Fin.coe_castSucc]; exact hlt) (hdomz e), norm_zero]
        linarith
      · exact (hf e w l hw hl i sign j hle z hz ha (hrF e w hw l i z.re hr)).trans hMb1
  -- on the fringe of the band before
  have hfringe : ∀ i sign (j : Fin m) (hlt : j.val + 1 < m) z, (fam.test i).workingAnchor ≤ z.re →
      (listThreshold L).Ready (fam.test i).path z.re →
      z ∈ ((fam.test i).geometry.room sign j).fringe →
      (∀ e, z ∈ (Em i e).domain sign ⟨(⟨j.val + 1, hlt⟩ : Fin m).castSucc, 0⟩) →
      dist (fun e => ((Em i e).raw sign ⟨(⟨j.val + 1, hlt⟩ : Fin m).castSucc, 0⟩).jet [] z)
          (ordinaryLimitTuple B (fun j => (b j : ℂ))) ≤ ρ / 2 ∧
        ∀ e (w : List (ComplexDerivativeSlot (n + k))), 1 ≤ w.length → w.length ≤ r →
          ‖((Em i e).raw sign ⟨(⟨j.val + 1, hlt⟩ : Fin m).castSucc, 0⟩).jet w z‖ ≤ Mb + 1 := by
    intro i sign j hlt z ha hr hz hdomz
    have hbs : z ∈ ((fam.test i).geometry.room sign j).belowSide :=
      BandRoom.fringe_subset_belowSide _ hz
    have hscale := hs i sign j z hz.1 (hrs i z.re hr)
    have hadj : ∀ e, ∀ w ∈ O.derivatives, ‖((Em i e).raw sign ⟨j.castSucc, 0⟩).jet w z -
        ((Em i e).raw sign ⟨(⟨j.val + 1, hlt⟩ : Fin m).castSucc, 0⟩).jet w z‖ ≤ min (ρ / 8) 1 := by
      intro e w hw
      have h := (P e).adjacent_difference w hw i sign j z hz ha (hrP e i z.re hr)
      unfold nextZeroPrefixJet at h
      rw [dif_pos hlt] at h
      exact h.trans (hT₀ _ hscale e)
    refine ⟨hdist_tuple _ _ (ρ / 4) (fun e => ?_) (hord i sign j z hz.1) (by positivity) le_rfl, ?_⟩
    · have h1 := hc e i sign j z hbs ha (hrC e i z.re hr)
      have h2 := (hadj e [] h0).trans (min_le_left _ _)
      rw [norm_sub_rev] at h2
      calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _
            (((Em i e).raw sign ⟨j.castSucc, 0⟩).jet [] z) _
        _ ≤ ρ / 8 + ρ / 8 := add_le_add h2 h1
        _ = ρ / 4 := by ring
    intro e w _ hwr
    have hw := hwords w hwr
    have hd1 := (hadj e w hw).trans (min_le_right _ _)
    have htri : ‖((Em i e).raw sign ⟨(⟨j.val + 1, hlt⟩ : Fin m).castSucc, 0⟩).jet w z‖ ≤
        ‖((Em i e).raw sign ⟨j.castSucc, 0⟩).jet w z‖ + 1 := by
      have := norm_sub_norm_le (((Em i e).raw sign ⟨(⟨j.val + 1, hlt⟩ : Fin m).castSucc, 0⟩).jet w z)
        (((Em i e).raw sign ⟨j.castSucc, 0⟩).jet w z)
      rw [norm_sub_rev] at this
      linarith
    rcases ordinary_or_earliestFree (F := F) w with hordw | ⟨l, hl⟩
    · have := (P e).ordinary_bound w hw hordw i sign j z hbs ha (hrP e i z.re hr)
      linarith [hMbP e]
    · rcases lt_or_ge (F.freeNode l) (⟨j.val + 1, hlt⟩ : Fin m) with hlt' | hle
      · obtain ⟨im, hmem⟩ := hl.1
        rw [evaluation_jet_discarded_free _ _
          ((A.core e).raw_independent sign ⟨(⟨j.val + 1, hlt⟩ : Fin m).castSucc, 0⟩)
          ((Em i e).raw sign ⟨(⟨j.val + 1, hlt⟩ : Fin m).castSucc, 0⟩) w l im hmem
          (by simp only [Fin.coe_castSucc]; exact hlt') (hdomz e), norm_zero]
        linarith
      · have hle' : j ≤ F.freeNode l :=
          le_trans (Fin.le_def.mpr (Nat.le_succ j.val)) hle
        have := hf e w l hw hl i sign j hle' z hbs ha (hrF e w hw l i z.re hr)
        linarith
  -- at the last depth
  have hterminal : ∀ i sign z, (∃ (sg : Bool) (j : Fin m), z ∈ ((fam.test i).geometry.room sg j).domain) →
      (∀ e, z ∈ (Em i e).domain sign ⟨Fin.last m, 0⟩) →
      dist (fun e => ((Em i e).raw sign ⟨Fin.last m, 0⟩).jet [] z)
          (ordinaryLimitTuple B (fun j => (b j : ℂ))) ≤ ρ / 2 ∧
        ∀ e (w : List (ComplexDerivativeSlot (n + k))), 1 ≤ w.length → w.length ≤ r →
          ‖((Em i e).raw sign ⟨Fin.last m, 0⟩).jet w z‖ ≤ ∑ p, |Mt p| := by
    intro i sign z hroom hdomz
    obtain ⟨sg, j, hroom⟩ := hroom
    have hdist := hord i sg j z hroom
    have hin : ∀ e, (fun j => (fam.test i).input z (Fin.castAdd k j)) ∈
        ((A.core e).coefficient sign 0).domain := fun e => by
      rw [input_castAdd]
      exact hdom e sign (mem_closedBall.mpr hdist)
    have hrep : ∀ e, ∃ rep : ((A.core e).raw sign ⟨Fin.last m, 0⟩).Representative,
        (fam.test i).input z ∈ ((A.core e).raw sign ⟨Fin.last m, 0⟩).domain rep ∧
        ∀ word, ((Em i e).raw sign ⟨Fin.last m, 0⟩).jet word z =
          complexIndependentJet word (((A.core e).raw sign ⟨Fin.last m, 0⟩).value rep)
            ((fam.test i).input z) := by
      intro e
      obtain ⟨W, rep, -, hzW, -, hloc⟩ :=
        ((Em i e).raw sign ⟨Fin.last m, 0⟩).locally_represented z (hdomz e)
      exact ⟨rep, hloc z ⟨hzW, hdomz e⟩⟩
    choose rep hrep using hrep
    have hval : ∀ e, ((Em i e).raw sign ⟨Fin.last m, 0⟩).jet [] z =
        (B e).zero.value ((fam.test i).ordinary.value z) := by
      intro e
      rw [(hrep e).2 []]
      have hid := (A.core e).terminal_identity sign 0 (rep e) _ (hrep e).1 (hin e)
      refine hid.trans ?_
      rw [input_castAdd]
      exact (hnear _ hdist).2 e sign
    refine ⟨hdist_tuple _ _ 0 (fun e => by rw [hval e, sub_self, norm_zero]) hdist le_rfl
      (by positivity), ?_⟩
    intro e w _ hwr
    have heq : ((A.core e).raw sign ⟨Fin.last m, 0⟩).value (rep e) =ᶠ[𝓝 ((fam.test i).input z)]
        ((A.core e).coefficient sign 0).value ∘ ordinaryProjection n k := by
      have hopen := (((A.core e).raw sign ⟨Fin.last m, 0⟩).domain_open (rep e)).inter
        (((A.core e).coefficient sign 0).domain_open.preimage (ordinaryProjection n k).continuous)
      filter_upwards [hopen.mem_nhds ⟨(hrep e).1, hin e⟩] with x hx
      exact (A.core e).terminal_identity sign 0 (rep e) x hx.1 hx.2
    rw [(hrep e).2 w, (complexIndependentJet_eventuallyEq heq w).eq_of_nhds]
    have hL : ordinaryProjection n k ((fam.test i).input z) ∈
        closedBall (fun j => (b j : ℂ)) δ := by
      rw [ordinaryProjection_input]
      exact mem_closedBall.mpr hdist
    exact (hMt (e, sign) _ hL w hwr).trans (le_sum_abs Mt (e, sign))
  -- the control
  refine ⟨listThreshold L, Mb + 1 + ∑ p, |Mt p|, by linarith [sum_abs_nonneg Mt], hexpr, ?_⟩
  intro i sign d z ha hr hread
  have hsum := sum_abs_nonneg Mt
  by_cases hdm : d.val = m
  · obtain rfl : d = Fin.last m := Fin.ext hdm
    have hroom : ∃ (sg : Bool) (j : Fin m), z ∈ ((fam.test i).geometry.room sg j).domain := by
      rcases hread.2 with ⟨hd, -⟩ | ⟨j, -, hz⟩ | ⟨-, hroom⟩
      · exact absurd hd (by simp)
      · exact ⟨sign, j, hz.1⟩
      · exact hroom
    obtain ⟨h1, h2⟩ := hterminal i sign z hroom hread.1
    exact ⟨h1, fun e w hw1 hwr => (h2 e w hw1 hwr).trans (by linarith)⟩
  · rcases hread.2 with ⟨hd, hz⟩ | ⟨j, hj, hz⟩ | ⟨hdm', -⟩
    · obtain ⟨j, rfl⟩ : ∃ j : Fin m, d = j.castSucc := ⟨⟨d.val, hd⟩, Fin.ext rfl⟩
      obtain ⟨h1, h2⟩ := hband i sign j z ha hr hz hread.1
      exact ⟨h1, fun e w hw1 hwr => (h2 e w hw1 hwr).trans (by linarith)⟩
    · have hlt : j.val + 1 < m := by have := d.isLt; omega
      obtain rfl : d = (⟨j.val + 1, hlt⟩ : Fin m).castSucc :=
        Fin.ext (by rw [Fin.coe_castSucc]; exact hj.symm)
      obtain ⟨h1, h2⟩ := hfringe i sign j hlt z ha hr hz hread.1
      exact ⟨h1, fun e w hw1 hwr => (h2 e w hw1 hwr).trans (by linarith)⟩
    · exact absurd hdm' hdm

end Positive

#print axioms ordinary_or_earliestFree
#print axioms exists_projection_jet_bound
#print axioms exists_admission
#print axioms positive_zeroPrefixControl

end Hilbert16.CleanRoom.PositiveAnalytic
