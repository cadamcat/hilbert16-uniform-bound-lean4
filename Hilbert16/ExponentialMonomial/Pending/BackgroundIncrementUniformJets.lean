import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.BackgroundIncrementValue
import Hilbert16.PacketCalculus.AmbientJetProducts
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.SourceChildEvaluations
/-! # Uniform requested jets of the actual adjacent background increment -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Q : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b Q ι} {E : ∀ idx, PacketEvaluation C (A.test idx)}

/-- Extract the EXISTING background_jets constant and choose D=max1(2*max0K).
On the owning fringe use fringe_subset_belowSide and the EXISTING
fringe_subset_next_belowSide. At the SAME original representatives transport
each evaluation jet by evaluation_jet_at_representative and bound their
difference by the sum of norms. Smoothness is on the room intersection.
For the value use the ORIGINAL unconditional background_fringe estimate,
even when the empty word was not requested. No child expansion is used.
Source: 04-calculus.tex:101–109,141–158,198–202,299–313,356–385. -/
theorem backgroundRoomIncrement_uniform_jets
    (B : UniformPacketBounds A E) :
    ∃ D : ℝ, 1 ≤ D ∧
      ∀ (idx : ι) (sign : Bool) (j : Fin m) (hnext : j.val + 1 < m)
        (l : Fin m) (R : CurrentRoom C sign j)
        (S : CurrentRoom C sign ⟨j.val + 1, hnext⟩) (z : ℂ),
        R.lift = (E idx).lift sign j → S.lift = (E idx).lift sign ⟨j.val + 1, hnext⟩ →
        (A.test idx).input z ∈ R.domain → (A.test idx).input z ∈ S.domain →
        z ∈ ((A.test idx).geometry.room sign j).fringe →
        B.threshold.Ready (A.test idx).path z.re →
        ContDiffOn ℝ (⊤ : ℕ∞) (backgroundRoomIncrement hnext l R S) (R.domain ∩ S.domain) ∧
        ‖backgroundRoomIncrement hnext l R S ((A.test idx).input z)‖ ≤
          B.constant * Real.exp (-B.fringePrecision *
            (((A.test idx).geometry.determination sign j).scale j z).re) ∧
        ∀ word ∈ Q.derivatives,
          ‖complexIndependentJet word (backgroundRoomIncrement hnext l R S)
            ((A.test idx).input z)‖ ≤ D := by
  obtain ⟨K, hK⟩ := B.background_jets
  refine ⟨max (1 : ℝ) (2 * max K 0), le_max_left _ _, ?_⟩
  intro idx sign j hnext l R S z hRlift hSlift hxR hxS hz hready
  let next : Fin m := ⟨j.val + 1, hnext⟩
  let x0 : ComplexSpace (n + k) := (A.test idx).input z
  have hzBelow : z ∈ ((A.test idx).geometry.room sign j).belowSide :=
    BandRoom.fringe_subset_belowSide _ hz
  have hzDomain : z ∈ ((A.test idx).geometry.room sign j).domain :=
    BandRoom.belowSide_subset_domain _ hzBelow
  have hzNextBelow : z ∈ ((A.test idx).geometry.room sign next).belowSide :=
    (SourceAlgebra.fringe_subset_next_belowSide (A.test idx).geometry hnext hz).1
  have hzNextDomain : z ∈ ((A.test idx).geometry.room sign next).domain :=
    BandRoom.belowSide_subset_domain _ hzNextBelow
  have hRbackground : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => (C.background sign j l).value (R.background l) x) R.domain :=
    ((C.background sign j l).smooth (R.background l)).mono
      (fun x hx => ((R.mem_domain x).mp hx).2 l)
  have hSbackground : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => (C.background sign next l).value (S.background l) x) S.domain :=
    ((C.background sign next l).smooth (S.background l)).mono
      (fun x hx => ((S.mem_domain x).mp hx).2 l)
  have hRcommon : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => (C.background sign j l).value (R.background l) x)
      (R.domain ∩ S.domain) := hRbackground.mono (fun _ hx => hx.1)
  have hScommon : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => (C.background sign next l).value (S.background l) x)
      (R.domain ∩ S.domain) := hSbackground.mono (fun _ hx => hx.2)
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) (backgroundRoomIncrement hnext l R S)
      (R.domain ∩ S.domain) := by
    unfold backgroundRoomIncrement
    exact ContDiffOn.sub hRcommon hScommon
  let rcur : RepresentativeAt (C.background sign j l)
      (((E idx).background sign j l).lift) x0 :=
    ⟨R.background l, ((R.mem_domain x0).mp hxR).2 l,
      (R.background_lift l).trans
        (hRlift.trans ((E idx).background_lift sign j l).symm)⟩
  let rnext : RepresentativeAt (C.background sign next l)
      (((E idx).background sign next l).lift) x0 :=
    ⟨S.background l, ((S.mem_domain x0).mp hxS).2 l,
      (S.background_lift l).trans
        (hSlift.trans ((E idx).background_lift sign next l).symm)⟩
  have hcur0 := evaluation_jet_at_representative
    ((E idx).background sign j l) hzDomain rcur []
  have hnext0 := evaluation_jet_at_representative
    ((E idx).background sign next l) hzNextDomain rnext []
  simp only [complexIndependentJet] at hcur0 hnext0
  have hvalue : ‖backgroundRoomIncrement hnext l R S x0‖ ≤
      B.constant * Real.exp (-B.fringePrecision *
        (((A.test idx).geometry.determination sign j).scale j z).re) := by
    unfold backgroundRoomIncrement
    dsimp only [x0]
    rw [← hcur0, ← hnext0]
    exact B.background_fringe idx sign j hnext l z hz hready
  refine ⟨hsmooth, ?_, ?_⟩
  · simpa only [x0] using hvalue
  · intro word hw
    have hcurJ := evaluation_jet_at_representative
      ((E idx).background sign j l) hzDomain rcur word
    have hnxtJ := evaluation_jet_at_representative
      ((E idx).background sign next l) hzNextDomain rnext word
    have hsub := independentJet_sub (R.domain_open.inter S.domain_open)
      hRcommon hScommon word (show x0 ∈ R.domain ∩ S.domain from ⟨hxR, hxS⟩)
    have hsub' : complexIndependentJet word (backgroundRoomIncrement hnext l R S) x0 =
        complexIndependentJet word
          (fun y => (C.background sign j l).value (R.background l) y) x0 -
        complexIndependentJet word
          (fun y => (C.background sign next l).value (S.background l) y) x0 := by
      unfold backgroundRoomIncrement
      exact hsub
    have hcurBound : ‖complexIndependentJet word
        (fun y => (C.background sign j l).value (R.background l) y) x0‖ ≤ max K 0 := by
      calc
        _ = ‖((E idx).background sign j l).jet word z‖ := by rw [← hcurJ]
        _ ≤ K := hK idx sign j l word hw z hzBelow hready
        _ ≤ max K 0 := le_max_left _ _
    have hnextBound : ‖complexIndependentJet word
        (fun y => (C.background sign next l).value (S.background l) y) x0‖ ≤ max K 0 := by
      calc
        _ = ‖((E idx).background sign next l).jet word z‖ := by rw [← hnxtJ]
        _ ≤ K := hK idx sign next l word hw z hzNextBelow hready
        _ ≤ max K 0 := le_max_left _ _
    calc
      ‖complexIndependentJet word (backgroundRoomIncrement hnext l R S) x0‖ =
          ‖complexIndependentJet word
              (fun y => (C.background sign j l).value (R.background l) y) x0 -
            complexIndependentJet word
              (fun y => (C.background sign next l).value (S.background l) y) x0‖ := by
        rw [hsub']
      _ ≤ ‖complexIndependentJet word
            (fun y => (C.background sign j l).value (R.background l) y) x0‖ +
          ‖complexIndependentJet word
            (fun y => (C.background sign next l).value (S.background l) y) x0‖ :=
          norm_sub_le _ _
      _ ≤ max K 0 + max K 0 := add_le_add hcurBound hnextBound
      _ = 2 * max K 0 := by ring
      _ ≤ max 1 (2 * max K 0) := le_max_right _ _

end Hilbert16.ExponentialMonomial
