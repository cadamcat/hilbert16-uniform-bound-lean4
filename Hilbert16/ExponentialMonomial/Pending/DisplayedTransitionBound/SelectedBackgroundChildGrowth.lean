import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.Pending.NextPhaseFringeMargin
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
/-! # Growth of a selected background coefficient on its incoming fringe

Source: 03-separation.tex:142–155; 04-calculus.tex:141–158,299–304.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus.SourceAlgebra

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The selected incoming fringe occurrence supplies both the requested
coefficient and its domain of growth. The common side weight pays the
specified margin at that fringe. -/
theorem selectedBackgroundChild_fringe_growth_at_margin
    {Q : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (L : PacketRequest m n k b) (K : ℝ) (growth : PacketLabelGrowth A E L K)
    (eta : ℝ) (positive : 0 < eta)
    (side : 2 * (|K| + 1) / eta ≤ Q.minimumSideWeight) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ (i : ι) (sign : Bool) (j : Fin m) (next : j.val + 1 < m)
        (l : Fin m) (α : Space (j.val + 1)),
        let child : PacketLabel m := ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, α⟩
        (⟨sign, child, some l, j, .fringe⟩ : PacketDomainUse m) ∈ L.domainUses →
        ∀ word ∈ L.derivatives, ∀ z ∈ ((A.test i).geometry.room sign j).fringe,
          (A.test i).InWindow B.threshold z.re → H.Ready (A.test i).path z.re →
          logPlusNorm (((E i).backgroundRaw l sign child).jet word z) ≤
            eta * (((A.test i).geometry.determination sign j).scale j z).re + |K| := by
  obtain ⟨Hg, hg, growthAt⟩ := growth
  obtain ⟨Hm, hm, margin⟩ := next_phase_growth_at_margin B.toUniformPacketBounds
    |K| (abs_nonneg K) eta positive side
  refine ⟨⟨Hg.comparisons ++ Hm.comparisons⟩, ?_, ?_⟩
  · intro e compared
    exact (List.mem_append.mp compared).elim (hg e) (hm e)
  · intro i sign j next l α child member word paid z hz window ready
    let jNext : Fin m := ⟨j.val + 1, next⟩
    let use : PacketDomainUse m := ⟨sign, child, some l, j, .fringe⟩
    have owned : use.Owned := Or.inr (Or.inl ⟨rfl, rfl⟩)
    have request : RequestedBackgroundLabel L sign jNext α l :=
      ⟨use, member, rfl, rfl, rfl, owned⟩
    have demand : (A.test i).BackgroundDemandAt L l sign child z :=
      ⟨use, member, rfl, rfl, rfl, owned, hz⟩
    have below := (fringe_subset_next_belowSide (A.test i).geometry next hz).1
    have readyGrowth : Hg.Ready (A.test i).path z.re :=
      fun e compared => ready e (List.mem_append_left _ compared)
    have readyMargin : Hm.Ready (A.test i).path z.re :=
      fun e compared => ready e (List.mem_append_right _ compared)
    have raw := growthAt.background_raw_growth i sign jNext α l request word paid z below
      ⟨window.1, readyGrowth⟩ demand
    have scale := ((A.test i).geometry.scale_re_positive (le_refl jNext) below.1).le
    have entering := (A.test i).path.enteringExceptional_nonnegative jNext
    exact margin i sign j next z hz window.2 readyMargin _
      (raw.trans (add_le_add (mul_le_mul_of_nonneg_right (le_abs_self K) scale)
        (mul_le_mul_of_nonneg_right (le_abs_self K) entering)))

#print axioms selectedBackgroundChild_fringe_growth_at_margin

end Hilbert16.ExponentialMonomial
