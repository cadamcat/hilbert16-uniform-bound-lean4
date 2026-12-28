import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.NumericalSourceCut
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.NumericalWeightThreshold
/-! # Numerical comparisons for polynomial transitions -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PaidByNumericalTail

open Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {base base' H H' : RateThreshold m}

/-- The extra cut can itself consist of rate and gap comparisons. -/
theorem of_commonFar (h : CommonFar A H) : PaidByNumericalTail A base H :=
  ⟨H, h, fun _ _ _ ready => ready⟩

/-- A target threshold already implied by the baseline needs no extra cut. -/
theorem of_ready_imp
    (h : ∀ i u, base.Ready (A.test i).path u → H.Ready (A.test i).path u) :
    PaidByNumericalTail A base H :=
  ⟨⟨[]⟩, CommonFar.nil, fun i u ready _ => h i u ready⟩

/-- Two cuts paid at a common baseline can be used together. -/
theorem append (one : PaidByNumericalTail A base H) (two : PaidByNumericalTail A base H') :
    PaidByNumericalTail A base ⟨H.comparisons ++ H'.comparisons⟩ := by
  obtain ⟨J, j, payJ⟩ := one
  obtain ⟨K, k, payK⟩ := two
  refine ⟨⟨J.comparisons ++ K.comparisons⟩, j.append k, fun i u baseReady ready => ?_⟩
  obtain ⟨readyJ, readyK⟩ := (RateThreshold.ready_append J K).mp ready
  exact (RateThreshold.ready_append H H').mpr ⟨payJ i u baseReady readyJ, payK i u baseReady readyK⟩

/-- A stronger baseline keeps any numerical payment for the same cut. -/
theorem of_stronger_base (h : PaidByNumericalTail A base H)
    (imp : ∀ i u, base'.Ready (A.test i).path u → base.Ready (A.test i).path u) :
    PaidByNumericalTail A base' H :=
  h.elim fun J ⟨num, pay⟩ => ⟨J, num, fun i u ready => pay i u (imp i u ready)⟩

end Hilbert16.CleanRoom.PaidByNumericalTail
