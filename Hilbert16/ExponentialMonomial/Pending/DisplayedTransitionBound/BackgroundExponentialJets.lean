import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.BackgroundIncrementValue
import Hilbert16.ExponentialMonomial.Pending.BackgroundIncrementUniformJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BoundedExponentialJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ScalarSubJetBound
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.PacketCalculus.CurrentMonomial
/-! # Uniformly bounded actual scalar background exponentials -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Uniform background jets give a single numerical bound for each
scalar exponential over all matching adjacent rooms and requested words. -/
theorem backgroundRoomExponential_uniform_jets
    {C : PacketCore Tag F n b} {Q : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b Q ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : DifferentiatedPacketBounds A E) (c : ℂ) :
    ∃ D : ℝ, 1 ≤ D ∧
      ∀ (idx : ι) (sign : Bool) (j : Fin m) (hnext : j.val + 1 < m)
        (l : Fin m) (word : List (ComplexDerivativeSlot (n + k))), word ∈ Q.derivatives →
        ∀ z ∈ ((A.test idx).geometry.room sign j).fringe,
        B.threshold.Ready (A.test idx).path z.re →
        ∀ (s : CurrentRoom C sign j) (S : CurrentRoom C sign ⟨j.val + 1, hnext⟩),
        s.lift = (E idx).lift sign j → S.lift = (E idx).lift sign ⟨j.val + 1, hnext⟩ →
        (A.test idx).input z ∈ s.domain → (A.test idx).input z ∈ S.domain →
        SubJetBound (fun x => Complex.exp (c * backgroundRoomIncrement hnext l s S x))
          ((A.test idx).input z) word D := by
  obtain ⟨D0, hD0, hinc⟩ := backgroundRoomIncrement_uniform_jets B.toUniformPacketBounds
  let D := max 1 (boundedExponentialJetConst (Q.derivatives.sup List.length) (‖c‖ * D0))
  refine ⟨D, le_max_left _ _, ?_⟩
  intro idx sign j hnext l word hw z hz hb s S hs hS hxs hxS
  have hi := hinc idx sign j hnext l s S z hs hS hxs hxS hz hb
  let U := s.domain ∩ S.domain
  have hU : IsOpen U := s.domain_open.inter S.domain_open
  have hxU : (A.test idx).input z ∈ U := ⟨hxs, hxS⟩
  have hj : SubJetBound (backgroundRoomIncrement hnext l s S) ((A.test idx).input z) word D0 := by
    intro v hv
    exact hi.2.2 v (Q.derivatives_sublist word hw v hv)
  have hcj := subJetBound_scalar_mul hU hi.1 hxU c hj
  exact (subJetBound_exp_of_uniform hU (contDiffOn_const.mul hi.1) hxU (Finset.le_sup hw) hcj).mono
    (le_max_right _ _)

end Hilbert16.ExponentialMonomial
