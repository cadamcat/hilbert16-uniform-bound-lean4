import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.SmoothJetNorm
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticBounds
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.DiscardedFreeJets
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

end Positive

end Hilbert16.CleanRoom.PositiveAnalytic
