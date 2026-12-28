import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Through
/-! # The empty chronological list and the exact zero exit -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} (X : Endpoint source)

theorem Endpoint.inputAt_self (h : X.Earlier X) : X.inputAt X h = id := by
  simp [Endpoint.inputAt]

theorem Endpoint.indexAt_self (h : X.Earlier X) : X.indexAt X h = id := by
  simp [Endpoint.indexAt]

theorem Retention.identity_project (x : Space (X.n + X.k)) :
    (Retention.identity X).project x = x := by
  funext i
  induction i using Fin.addCases <;> simp only [project, Fin.append_left, Fin.append_right] <;> rfl

theorem Retention.identity_position (j : Fin (X.n + X.k)) :
    (Retention.identity X).position j = j := by
  induction j using Fin.addCases <;> simp only [position, Fin.addCases_left,
    Fin.addCases_right] <;> rfl

/-- No coordinate is changed, and no new scale is needed.
Source: `05-elimination.tex:676–693`. -/
def Segment.identity : Segment X X X where
  retention := Retention.identity X
  clock := id
  initial := Or.inl ⟨rfl, HEq.rfl, rfl⟩
  earlier := Or.inl rfl
  sameFlag := rfl
  sameFree := rfl
  changes := []
  expands := List.append_nil _

namespace Segment

theorem identity_input : (identity X).input = id := by
  funext x
  rw [input, atStart, X.inputAt_self]
  exact Retention.identity_project X x

theorem identity_index : (identity X).index = id := by
  funext i
  rw [index, X.indexAt_self]
  rfl

theorem identity_hits : (identity X).Hits where
  slots := le_rfl
  analytic := by rw [identity_input]; exact analyticOnNhd_id
  inside := by rw [identity_input]; exact mapsTo_id _
  current := by intro x _ i; rw [identity_input]; rfl
  explicit := by intro x _ i; rw [identity_input]; rfl
  values := by intro i x _; rw [identity_input]; rfl
  strict := by rw [identity_index]; exact strictMono_id
  exact_hit := by intro a; rw [identity_input, identity_index]; rfl

theorem identity_valid : ∀ i c, (identity X).changes[i]? = some c →
    (identity X).validChange i c := by
  intro i c h
  simp [identity] at h

theorem identity_noRestriction : (identity X).noRestriction := by
  intro l
  simp [identity]

end Segment

/-- If the selected paired array vanishes, the original history
already gives the required formal zero with an exact hit.
Source: `05-elimination.tex:623–626,687–690`. -/
theorem exact_of_zero (i : Fin (X.d + 1)) (h : (X.slots i).core.tree.array.IsZero) :
    ExactOutput X i := by
  apply X.reached
  apply X.reached
  exact ⟨Segment.identity X, Segment.identity_hits X, Segment.identity_valid X,
    le_rfl, h, id, Or.inl ⟨rfl, HEq.rfl, rfl⟩⟩

#print axioms Segment.identity_hits
#print axioms exact_of_zero

end Hilbert16.CleanRoom
