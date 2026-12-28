import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint

private lemma atHeight_re (sign : Bool) (u v : ℝ) : (atHeight sign u v).re = u := by
  simp [atHeight]

private lemma signedHeight_atHeight (sign : Bool) (u v : ℝ) :
    signedHeight sign (atHeight sign u v) = v := by
  cases sign <;> simp [signedHeight, atHeight, lateralSign]

private lemma atHeight_good_mem_domain {sign : Bool} (room : BandRoom sign) {u : ℝ}
    (hu : room.start < u) : atHeight sign u (room.good u) ∈ room.domain := by
  obtain ⟨h1, h2, h3⟩ := room.ordered u hu
  have hc := room.collar_positive u hu
  have hs := room.side_positive u hu
  dsimp [BandRoom.domain]
  rw [atHeight_re, signedHeight_atHeight]
  refine ⟨hu, by linarith, by linarith⟩

private lemma start_lt_of_domain_subset_and_start_lt {sign : Bool}
    {A B : BandRoom sign} (hdom : A.domain ⊆ B.domain) {u : ℝ} (hu : A.start < u) :
    B.start < u := by
  have hz : atHeight sign u (A.good u) ∈ A.domain :=
    atHeight_good_mem_domain A hu
  have hzB := hdom hz
  dsimp [BandRoom.domain] at hzB
  rw [atHeight_re] at hzB
  exact hzB.1

/-- A successor of a prescribed angular cut is a successor of the original
family at the total shift, retaining its comparison expressions.
Source: 03-separation.tex:91–112,197–204; 04-calculus.tex:46–77. -/
/- At each member, rewrite the cut's path, ordinary test, anchor and lift.
For a point past a final room start, its good contour belongs to that room;
domain inclusion therefore puts the point past the cut room start.
Apply the supplied successor's retained-join clauses, then the restriction's
global good-contour equality and collar intersection. Add the two shifts;
use the retained threshold to transport the comparison expressions. -/
theorem passiveSourceCut_successor
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {Cr : PacketCore Tag F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest Cr R}
    {V : PacketAvailability Cr plan} {rateConstant : ℝ}
    {R R' : PacketRequest m n k b}
    (S B : SelectedHistoryFamily V rateConstant R)
    (T : SelectedHistoryFamily V rateConstant R')
    (cut : ℕ → ℝ) (cutShift totalShift : ℝ)
    (restriction : ∀ a, PacketTestStartRestriction
      (S.family.test a) (B.family.test a) (cut a)
        ((S.family.test a).workingAnchor + cutShift))
    (lifts : ∀ a, (B.evaluation a).lift = (S.evaluation a).lift)
    (threshold : B.family.threshold = S.family.threshold)
    (successor : B.Successor (totalShift - cutShift) T)
    (domains : ∀ a sign j,
      ((T.family.test a).geometry.room sign j).domain ⊆
        ((B.family.test a).geometry.room sign j).domain)
    (expressions : ExpressionsKept B.family T.family) :
    S.Successor totalShift T ∧ ExpressionsKept S.family T.family := by
  refine ⟨fun q => ?_, fun e he => ?_⟩
  · have hrest := restriction q
    have hsucc := successor q
    rcases hsucc with ⟨hpathB, hanchorB, hliftB, hjoinsB⟩
    refine ⟨?_, ?_, ?_, fun sign j hj => ?_⟩
    · rcases hpathB with ⟨h1, h2, h3, h4, h5, h6⟩
      rw [hrest.path] at h1 h2 h3 h4 h5
      rw [hrest.ordinary] at h6
      exact ⟨h1, h2, h3, h4, h5, h6⟩
    · rw [hanchorB, hrest.anchor]
      ring
    · rw [hliftB, lifts q]
    · obtain ⟨hepsB, hgoodB, hcollarB⟩ := hjoinsB sign j hj
      refine ⟨?_, ?_, ?_⟩
      · rw [hepsB, congrFun hrest.epsilon j]
      · intro u huT huS
        have huB : ((B.family.test q).geometry.room sign j).start < u :=
          start_lt_of_domain_subset_and_start_lt (domains q sign j) huT
        have hgoodTB := hgoodB u huT huB
        have hgoodBS := (hrest.rooms sign j).2.1
        rw [hgoodTB, hgoodBS]
      · intro z hz huS
        have hzB_domain : z ∈ ((B.family.test q).geometry.room sign j).domain :=
          domains q sign j hz.1
        have hstartB : ((B.family.test q).geometry.room sign j).start < z.re := by
          dsimp [BandRoom.domain] at hzB_domain
          exact hzB_domain.1
        have hzB_collar := hcollarB z hz hstartB
        have hcollar_eq := hrest.collars sign j
        rw [hcollar_eq] at hzB_collar
        exact hzB_collar.1
  · rw [← threshold] at he
    exact expressions e he

end Hilbert16.OrdinaryPacketPackages
