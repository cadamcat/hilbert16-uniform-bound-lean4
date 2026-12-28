import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.ChargeScan
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CollectedTerms
import Hilbert16.CleanRoom.EachStep
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RegularPrefixNoCharge
import Hilbert16.CleanRoom.Transport
import Hilbert16.Retest.PrefixSupport
/-! # Charges of the actual nonnegative scalar stores of a history -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Positivity of every exposed exponent of the scalar operation
at a nonnegative-order table. -/
def Instruction.nonnegativeReadings : Instruction → Prop
  | .absorb (m := M) f => f.allReadings (fun γ => 0 ≤ exponentOfCoordinates M γ)
  | _ => True

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {U V : Endpoint source}

namespace Endpoint

/-- The nonnegative reading test at a real store uses the monomial
names of that very preceding chart, hence supplies no divisor. -/
theorem each_nonnegative_charge (V : Endpoint source) :
    V.EachStep (fun U _ i => i.nonnegativeReadings →
      ∀ {M K : ℕ} (F : FlagSignature M K), Factors.charge F U.instructions i = []) := by
  rcases V with ⟨Tag,m,k,n,d,G,c,Y,B,⟨free,H⟩⟩
  change H.endpoint.EachStep _
  induction H with
  | start O same =>
    intro j i h
    change ([] : List Instruction)[j]? = some i at h
    simp at h
  | @absorb _ _ _ _ Y B H r f adm ok pos can ih =>
    let s (a : ℕ) := a + (Stage.store_tail Y B f ok r can).choose
    refine ih.append (.absorb f) id s rfl ?_
    intro _ nonnegative _ _ F
    exact (StageHistory.mk free H).endpoint.charge_nonnegative_readings f nonnegative F
  | move H M ok points ih =>
    refine ih.append M.instruction (M.input k) id rfl ?_
    intro _ _ _ _ F
    cases M <;> rfl
  | @implicit _ _ _ _ b u Y B H idx r reg ok s _ _ ih =>
    let J := (Stage.solveWithRaws Y B idx r reg).get ok
    exact ih.append (.solve b u idx) J.input s rfl (by intro _ _ M K F; rfl)
  | adjust H _ _ _ _ ih => exact ih.append .adjust id id rfl (by intro _ _ M K F; rfl)
  | narrow H U W _ _ ih => exact ih.append (.narrow U W) id id rfl (by intro _ _ M K F; rfl)
  | subsequence H s _ ih => exact ih.append .select id s rfl (by intro _ _ M K F; rfl)

end Endpoint

namespace Factors

variable {M K : ℕ} (F : FlagSignature M K)

theorem scan_empty_of_each (start tail : List Instruction)
    (test : ∀ j i, tail[j]? = some i → charge F (start ++ tail.take j) i = []) :
    scan F start tail = [] := by
  induction tail generalizing start with
  | nil => rfl
  | cons c cs ih =>
    have head : charge F start c = [] := by simpa using test 0 c rfl
    rw [scan,head,List.nil_append]
    apply ih
    intro j i h
    have read := test (j+1) i (by simpa using h)
    simpa only [List.take_succ_cons,List.append_assoc,List.singleton_append] using read

/-- The actual stores in a fixed suffix all use their own preceding
chart. Consequently whole nonnegative-order operations in that
suffix accrue no charges. -/
theorem scan_actual_nonnegative_suffix (h : U.Earlier V)
    (only : ∀ i ∈ V.instructions.drop U.instructions.length, i.nonnegativeReadings) :
    scan F U.instructions (V.instructions.drop U.instructions.length) = [] := by
  let tail := V.instructions.drop U.instructions.length
  have pref := h.instructions_eq
  rw [← show U.instructions.length=U.path.length by simp [Endpoint.instructions]] at pref
  have full : V.instructions = U.instructions ++ tail := by
    calc
      V.instructions = V.instructions.take U.instructions.length ++ tail :=
        (List.take_append_drop _ _).symm
      _ = _ := by rw [pref]
  apply scan_empty_of_each
  intro j i read
  have get : V.instructions[U.instructions.length+j]? = some i := by
    rw [full,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
    exact read
  have actual := V.each_nonnegative_charge _ _ get (only _ (List.mem_of_getElem? read)) F
  have len : U.instructions.length+j ≤ V.path.length := by
    have lt := (List.getElem?_eq_some_iff.mp get).choose
    simpa [Endpoint.instructions] using lt.le
  rw [V.atStep_instructions len,full,List.take_append,List.take_of_length_le (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left] at actual
  exact actual

end Factors

#print axioms Endpoint.each_nonnegative_charge
#print axioms Factors.scan_actual_nonnegative_suffix

end Hilbert16.CleanRoom
