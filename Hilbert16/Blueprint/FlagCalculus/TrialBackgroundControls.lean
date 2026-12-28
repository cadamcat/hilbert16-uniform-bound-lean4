import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.BackgroundOrder
import Hilbert16.Blueprint.FlagCalculus.CompleteOriginalTrials
import Hilbert16.Blueprint.FlagCalculus.StartRestrictedGeometry
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.BackgroundImaginarySlope
import Hilbert16.Blueprint.Pending.BackgroundRealPoint
import Hilbert16.Blueprint.Systems
/-! # Actual background controls on the retained trial packet regions -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- Equal free paths and retained determinations give literal equality of
their actual background functions. -/
theorem AngularGeometry.background_eq_of_path_heq {m k : ℕ} {F : FlagSignature m k}
    {P Q : FreePath F} (G : AngularGeometry P) (H : AngularGeometry Q)
    (path : P = Q) (determination : HEq G.determination H.determination) :
    ∀ sign band, (G.determination sign band).background = (H.determination sign band).background := by
  cases path
  have h := eq_of_heq determination
  intro sign band
  rw [h]

/-- The ROOT background control bounds the common original reference
jets even on later bands whose complex domains do not meet the real ray.
Source: 04-calculus.tex:46–57,141–158,751–786. -/
theorem ControlledPacketTests.background_reference_jets {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (first : Fin m) (zero : first.val = 0)
    (i : ι) (sign : Bool) (band l : Fin m) (a : ℕ) (order : a ≤ R.taylorOrder + 1)
    (u : ℝ) (after_start : (A.test i).geometry.commonStart < u) :
    ‖realJet a (A.backgroundControl i sign band l).reference u‖ ≤ A.commonBound := by
  have hray := (A.test i).geometry.root_ray first zero true u (by
    rwa [(A.test i).geometry.common_start])
  have hdomain := A.background_domain i true first l
    ⟨hray, (A.test i).cut_le_re_of_mem_room hray⟩
  have heq : (A.backgroundControl i sign band l).reference =
      (A.backgroundControl i true first l).reference := by
    funext v
    rw [A.background_reference i sign band l v, A.background_reference i true first l v]
  rw [heq]
  exact ((A.backgroundControl i true first l).realJetBound_at_real a order u hdomain).trans
    (A.background_bound i true first l)

/-- Original background functions provide complete lower-order controls
on the actual new trial regions. Constants precede the member and region;
no new background-control output is an input.
Source: 04-calculus.tex:34–57,141–158,751–786. -/
theorem controlled_trial_backgrounds {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {old next : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b old ι) (first : Fin m) (zero : first.val = 0)
    (order : next.taylorOrder ≤ old.taylorOrder) (tests : ι → PacketTest F n b next)
    (paths : ∀ i, (tests i).path = (A.test i).path)
    (determinations : ∀ i, HEq (tests i).geometry.determination (A.test i).geometry.determination)
    (domains : ∀ i sign band, ((tests i).geometry.room sign band).domain ⊆
      ((A.test i).geometry.room sign band).domain)
    (heights : ∀ i sign band z, z ∈ ((tests i).geometry.room sign band).domain → |z.im| < 1) :
    ∃ B : ι → Bool → Fin m → Fin m → ControlledBackground next.taylorOrder,
      (∀ i sign band l, ((tests i).geometry.room sign band).domain ⊆ (B i sign band l).domain) ∧
      (∀ i sign band l, EqOn (B i sign band l).value
        (fun z => ((tests i).geometry.determination sign band).background z l)
          ((tests i).geometry.room sign band).domain) ∧
      (∀ i sign band l u, (B i sign band l).reference u =
        ((tests i).path.referenceBackground u l : ℂ)) ∧
      ∀ i sign band l, (B i sign band l).constant ≤
        (1 + ((old.taylorOrder + 1 : ℕ) : ℝ) * ((old.taylorOrder + 1).factorial : ℝ)) * A.commonBound := by
  classical
  have source i sign band l := background_order_restriction_proof
    old.taylorOrder next.taylorOrder order (A.backgroundControl i sign band l)
    (A.test i).geometry.commonStart A.commonBound A.commonBound_positive
    (fun a ha u hu => A.background_reference_jets first zero i sign band l a ha u hu)
  choose B hdomain hreference hvalue hconstant using source
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro i sign band l z hz
    rw [hdomain]
    have hold := domains i sign band hz
    exact ⟨A.background_domain i sign band l
      ⟨hold, (A.test i).cut_le_re_of_mem_room hold⟩, by
      have h := hold.1
      rwa [(A.test i).geometry.common_start] at h, heights i sign band z hz⟩
  · intro i sign band l z hz
    rw [hvalue]
    have hbg := (tests i).geometry.background_eq_of_path_heq (A.test i).geometry
      (paths i) (determinations i) sign band
    rw [hbg]
    exact A.background_value i sign band l (domains i sign band hz)
  · intro i sign band l u
    rw [hreference, A.background_reference, paths i]
  · intro i sign band l
    rw [hconstant]
    have h := A.background_bound i sign band l
    nlinarith

#print axioms AngularGeometry.background_eq_of_path_heq
#print axioms ControlledPacketTests.background_reference_jets
#print axioms controlled_trial_backgrounds

end Hilbert16.Blueprint
