import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.ChildUpgradeTransport.Identities
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.EarlierRawComparison
/-!
# Actual old values under a same-path successor

The retained physical input and lift identify the raw and logarithmic
representatives on their actual common domains.
Source: 03-separation.tex:270–294,1065–1116.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Hilbert16.Blueprint
open scoped BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

open Hilbert16.PackageProofs.ChildUpgradeTransport

/-- The actual raw prefix is unchanged on the intersection of its domains. -/
theorem probe_same_path_prefix_value
    {R R' : PacketRequest m n k b} {T : PacketTest F n b R} {T' : PacketTest F n b R'}
    (E : PacketEvaluation C T) (E' : PacketEvaluation C T')
    (same : SamePacketPath T T') (lifts : E'.lift = E.lift)
    (sign : Bool) (j : Fin m) (coeff : Fin j.val → ℝ) (z : ℂ)
    (hz : z ∈ E.domain sign ⟨j.castSucc, coeff⟩)
    (hz' : z ∈ E'.domain sign ⟨j.castSucc, coeff⟩) :
    (E'.raw sign ⟨j.castSucc, coeff⟩).jet [] z =
      (E.raw sign ⟨j.castSucc, coeff⟩).jet [] z := by
  apply probe_lifted_empty_jet_eq _ _ _ z hz' hz
    (congrFun (samePacketPath_input_eq _ _ same).symm z)
  rw [E'.raw_lift, E.raw_lift, lifts]

/-- Retained logarithmic lifts identify every scale at the same old band. -/
theorem probe_same_path_band_scales
    {R R' : PacketRequest m n k b} {T : PacketTest F n b R} {T' : PacketTest F n b R'}
    (E : PacketEvaluation C T) (E' : PacketEvaluation C T')
    (same : SamePacketPath T T') (lifts : E'.lift = E.lift)
    (sign : Bool) (j l : Fin m) (z : ℂ)
    (hz : z ∈ (T.geometry.room sign j).domain)
    (hz' : z ∈ (T'.geometry.room sign j).domain) :
    (T'.geometry.determination sign j).scale l z =
      (T.geometry.determination sign j).scale l z := by
  have hlog := probe_lifted_empty_jet_eq (E'.logarithm sign j l) (E.logarithm sign j l)
    (by rw [E'.logarithm_lift, E.logarithm_lift, lifts]) z hz' hz
    (congrFun (samePacketPath_input_eq _ _ same).symm z)
  rw [E'.logarithm_identity sign j l z hz', E.logarithm_identity sign j l z hz] at hlog
  exact congrArg Complex.exp hlog

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
