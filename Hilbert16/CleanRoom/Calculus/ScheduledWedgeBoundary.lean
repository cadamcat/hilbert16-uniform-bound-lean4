import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledJetWeight
import Hilbert16.CleanRoom.Calculus.ScheduledLocalJets
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeFamily
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeFinish
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeFunctions
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeGeometry
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeOrder
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeProximity
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.InnerLevels
import Hilbert16.Separation.Pending.InnerGoodSlab
/-! # The stopping contour and the common root jet

At the good contour the last comparison bounds the corrected
function by twice its tolerance. On the central ray the two
zero-prefix jets agree, so a bound obtained with the upper
determination applies on both sides.
Source: `03-separation.tex:435–481,1197–1209`,
`04-calculus.tex:34–77,540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R Q : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
  {T : PacketTest F n b R} {p j : Fin m} {E : PacketEvaluation C T} {W : JetWeight F p}
  {w : List (ComplexDerivativeSlot (n + k))} {s : Bool} {z : ℂ} {a η : ℝ} {g : ℂ → ℂ}

theorem JetWeight.Near.boundary (near : W.Near E w a η g) (past : T.geometry.commonStart < a)
    (edge : ∀ s v, v ∈ (T.geometry.room s p).fringe → a ≤ v.re → ‖W.error E s p w v‖ ≤ η)
    (z : ℂ) (hz : z ∈ closure (goodCut T p a)) (s : Bool)
    (eq : signedHeight s z = (T.geometry.room s p).good z.re) : ‖g z‖ ≤ η + η := by
  obtain ⟨after, below⟩ := (innerGoodDomain_slab_closure T.geometry p past).1 z hz
  have started := past.trans_le after
  have width := (T.geometry.room s p).collar_positive z.re (by rwa [T.geometry.common_start])
  have collar : z ∈ (T.geometry.room s p).collar :=
    pointOnCollar (T := T) started ((sub_lt_self _ width).trans_eq eq.symm) (eq.trans_lt (lt_add_of_pos_right _ width))
  have side := (T.geometry.room s p).side_positive z.re collar.1.1
  have mid := ((T.geometry.room s p).ordered z.re collar.1.1).2.1
  have hit : z ∈ (T.geometry.room s p).fringe := ⟨collar.1, by linarith, by linarith⟩
  have sign := wedgeSign_on_edge (T := T) started eq
  have close := near p le_rfl z after (by rw [sign]; exact collar.1) (fun h => (lt_irrefl _ h).elim)
  rw [sign] at close
  exact (norm_le_norm_sub_add _ _).trans (add_le_add close (edge s z hit after))

theorem JetWeight.Near.atSide (near : W.Near E w a η g) (le : j ≤ p)
    (hit : z ∈ (T.geometry.room s j).belowSide)
    (inside : z ∉ (T.geometry.room s j).fringe) (height : 0 ≤ signedHeight s z)
    (read : ∀ t, z ∈ (T.geometry.room t j).belowSide → z ∈ E.domain t ⟨j.castSucc, 0⟩)
    (late : a ≤ z.re) : ‖g z - W.error E s j w z‖ ≤ η := by
  have mem := firstInsideWedge hit inside height
  by_cases same : wedgeSign z = s
  · have close := near j le z late (by rw [same]; exact hit.1) (fun _ => (mem.2 _).le)
    rwa [same] at close
  have first : j.val = 0 := Nat.eq_zero_of_not_pos fun pos =>
    same (wedgeSign_of_pos (signedHeight_positive_of_nonroot T.geometry pos hit.1))
  have eq : z.im = 0 := by
    cases s <;> simp [wedgeSign, signedHeight, lateralSign] at same height <;> linarith
  have room (t) := firstBelowGood (G := T.geometry) first mem.1
    (by simp [signedHeight, eq] : 0 ≤ signedHeight t z) (mem.2 t).le
  have close := near j le z late (room _).1 (fun _ => (mem.2 _).le)
  have sign : wedgeSign z = true := if_pos eq.ge
  rw [sign] at close
  unfold error jetError at close ⊢
  cases s
  · rwa [rootJet_eq E first (read true (room _)) (read false (room _)) w] at close
  · exact close

#print axioms JetWeight.Near.boundary
#print axioms JetWeight.Near.atSide

end Hilbert16.CleanRoom.Route
