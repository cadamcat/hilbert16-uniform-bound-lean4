import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.Pending.NextPhaseFringeMargin
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
/-! # Growth of a derivative child on its transition fringe

Source: 03-separation.tex:132–147; 04-calculus.tex:288–313,356–402.
-/

set_option autoImplicit false

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The nonterminal child of a derivative transition has its own next-band
bound at the points paid by the actual use on the parent's fringe. -/
theorem deriv_later_child_norm_bound_of_use
    {Labels S W : PacketRequest m n k b} {ι : Type}
    {V : PacketAtlas Tag F n b} {A : ControlledPacketTests F b W ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {B : DifferentiatedPacketBounds A E}
    {L : ∀ i, TailEvalOn S V (E i)} {K K₀ η : ℝ}
    (hGrowth : TailLabelGrowth Labels S V A L K)
    (hK : K ≤ K₀) (hK₀ : 0 ≤ K₀)
    (hside : 2 * (K₀ + 1) / η ≤ W.minimumSideWeight)
    (hη : 0 < η) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign (j : Fin m) (hj : j.val + 1 < m) (α : Space j.val) (a : ℝ)
        (huse : (⟨sign, PacketLabel.child j α a, none, j, .fringe⟩ : PacketDomainUse m) ∈
          Labels.domainUses)
        (word : List (ComplexDerivativeSlot (n + k))) (hword : word ∈ Labels.derivatives)
        z, z ∈ ((A.test i).geometry.room sign j).fringe →
          (A.test i).workingAnchor - S.backstep < z.re →
          B.threshold.Ready (A.test i).path z.re → H.Ready (A.test i).path z.re →
          ‖((L i).raw sign (PacketLabel.child j α a)).jet word z‖ ≤
            Real.exp (η * (((A.test i).geometry.determination sign j).scale j z).re + K₀) := by
  rcases hGrowth with ⟨HG, hHG, hbelow, _⟩
  obtain ⟨HM, hHM, hmargin⟩ :=
    Hilbert16.PacketCalculus.SourceAlgebra.next_phase_growth_at_margin
      B.toUniformPacketBounds K₀ hK₀ η hη hside
  refine ⟨⟨HG.comparisons ++ HM.comparisons⟩, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hHG e he
    · exact hHM e he
  · intro i sign j hj α a huse word hword z hz bandStart hB hH
    let l : Fin m := ⟨j.val + 1, hj⟩
    have hbelowSide :=
      (Hilbert16.PacketCalculus.SourceAlgebra.fringe_subset_next_belowSide
        (A.test i).geometry hj hz).1
    have hScale : 0 ≤
        (((A.test i).geometry.determination sign l).scale l z).re :=
      ((A.test i).geometry.scale_re_positive le_rfl hbelowSide.1).le
    have hExceptional : 0 ≤ (A.test i).path.enteringExceptional l :=
      (A.test i).path.enteringExceptional_nonnegative l
    have hHgrowth : HG.Ready (A.test i).path z.re := by
      intro e he
      exact hH e (List.mem_append_left _ he)
    have hHmargin : HM.Ready (A.test i).path z.re := by
      intro e he
      exact hH e (List.mem_append_right _ he)
    let U := (A.test i).onTail S (L i).room
    have onFringe : z ∈ U.ownerRegion sign j .fringe :=
      (A.test i).mem_ownerRegion_onTail (L i).room sign j .fringe bandStart hz
    have demand : U.MainDemandAt Labels sign ⟨l.castSucc, Fin.snoc α a⟩ z := by
      refine Or.inr ⟨⟨sign, PacketLabel.child j α a, none, j, .fringe⟩, huse,
        rfl, rfl, ?_, Or.inr (Or.inl ⟨rfl, rfl⟩), onFringe⟩
      simp [PacketLabel.child, l]
    have onBand : z ∈ U.ownerRegion sign l .band :=
      (A.test i).mem_ownerRegion_onTail (L i).room sign l .band bandStart hbelowSide
    have hpoint := hbelow i sign l (Fin.snoc α a) word hword z
      ⟨⟨onBand, bandStart.le, hHgrowth⟩, demand⟩
    have hpointGrowth : logPlusNorm (((L i).raw sign
        (⟨l.castSucc, Fin.snoc α a⟩ : PacketLabel m)).jet word z) ≤
        K₀ * (((A.test i).geometry.determination sign l).scale l z).re +
          K₀ * (A.test i).path.enteringExceptional l := by
      have h1 := mul_nonneg (sub_nonneg.mpr hK) hScale
      have h2 := mul_nonneg (sub_nonneg.mpr hK) hExceptional
      linarith
    have hpoint' : logPlusNorm (((L i).raw sign (PacketLabel.child j α a)).jet word z) ≤
        K₀ * (((A.test i).geometry.determination sign l).scale l z).re +
          K₀ * (A.test i).path.enteringExceptional l := by
      have hscaleEq : (⟨l.castSucc, Fin.snoc α a⟩ : PacketLabel m) =
          PacketLabel.child j α a := by simp [PacketLabel.child, l]
      rw [hscaleEq] at hpointGrowth
      exact hpointGrowth
    have hmargin' := hmargin i sign j hj z hz hB hHmargin
      (((L i).raw sign (PacketLabel.child j α a)).jet word z) hpoint'
    have normBound : ‖((L i).raw sign (PacketLabel.child j α a)).jet word z‖ ≤
        Real.exp (logPlusNorm (((L i).raw sign (PacketLabel.child j α a)).jet word z)) := by
      unfold logPlusNorm
      have positive : 0 < max 1 ‖((L i).raw sign (PacketLabel.child j α a)).jet word z‖ :=
        zero_lt_one.trans_le (le_max_left _ _)
      rw [Real.exp_log positive]
      exact le_max_right _ _
    exact normBound.trans (Real.exp_le_exp.mpr hmargin')

#print axioms deriv_later_child_norm_bound_of_use

end Hilbert16.OwningSymbols
