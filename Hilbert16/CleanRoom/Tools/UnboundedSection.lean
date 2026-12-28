import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.AmbientProjection
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.EachStep
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftOpenSelect
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.SectionInput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SingleChange
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StableStep
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Transport
/-! # The section of the selected derivative center -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- A zero section does not change the stored slot count. -/
theorem Endpoint.each_restrict_slots (E : Endpoint source) :
    E.EachStep (fun U V i => match i with
      | .restrict _ => U.d = V.d
      | _ => True) := by
  rcases E with ⟨Tag, m, k, n, d, G, c, Y, B, ⟨free,H⟩⟩
  change H.endpoint.EachStep _
  induction H with
  | start O _ =>
    intro j i h
    change ([] : List Instruction)[j]? = some i at h
    simp at h
  | @absorb _ _ _ _ Y B H r f _ ok _ can ih =>
    exact ih.append (.absorb f) id (fun a => a + (Stage.store_tail Y B f ok r can).choose) rfl (fun _ => trivial)
  | move H M _ _ ih =>
    exact ih.append M.instruction (M.input _) id rfl (fun _ => by cases M <;> first | trivial | rfl)
  | @implicit _ _ _ _ b u Y B H idx r reg ok s _ _ ih =>
    exact ih.append (.solve b u idx) ((Stage.solveWithRaws Y B idx r reg).get ok).input s rfl (fun _ => trivial)
  | adjust H _ _ _ _ ih => exact ih.append .adjust id id rfl (fun _ => trivial)
  | narrow H U W _ _ ih => exact ih.append (.narrow U W) id id rfl (fun _ => trivial)
  | subsequence H s _ ih => exact ih.append .select id s rfl (fun _ => trivial)

/-- An actual last restriction supplies the section required for a lift. -/
theorem SectionOf.of_restrict {W J : Endpoint source} (step : W.Earlier J) {a : ℕ}
    (instr : J.instructions = W.instructions ++ [.restrict a]) : SectionOf W J := by
  obtain ⟨wn,jn,k,_,_⟩ := W.restrict_inputAt step instr
  obtain ⟨read,prior⟩ := Segment.last_instruction step instr
  have count := J.each_restrict_slots _ _ read
  change (J.atStep (J.path.length-1)).d = (J.atStep (J.path.length-1+1)).d at count
  rw [prior,show J.path.length-1+1 = J.path.length by
    have := Endpoint.one_step_length instr
    omega, J.atStep_length] at count
  exact ⟨wn.trans (congrArg (·+1) jn.symm),k,count,step,by rw [jn]; exact instr⟩

namespace InductionCases

/-- The selected projected center is an actual section of its regular
ambient history, followed by selections. -/
theorem projected.section_receipt {X Z : Endpoint source} {i : Fin (X.d+1)}
    {p : ℕ} {j : Fin (Z.d+1)} {l : ℕ} {s : ℕ → ℕ} {w : ℕ → ℝ}
    (h : projected X i p Z j l s w) : Reached source fun W => Reached source fun J =>
      SectionOf W J ∧ J.Earlier Z ∧ (∃ j₀ : Fin (J.d+1), j.val = j₀.val) := by
  obtain ⟨_,_,_,_,_,_,TagY,mY,kY,nY,dY,FY,bY,YY,BY,HY,
    TagW,mW,kW,nW,dW,FW,bW,YW,BW,HW,TagJ,mJ,kJ,nJ,dJ,FJ,bJ,YJ,BJ,HJ,
    z,j₀,a,b,u,start,step,pick,axis,center,dim,dimY,slot,slot',steps,sectionSteps,tail,read⟩ := h
  apply HW.endpoint.reached
  apply HJ.endpoint.reached
  exact ⟨SectionOf.of_restrict step sectionSteps,pick,j₀,slot'⟩

#print axioms projected.section_receipt

end InductionCases

namespace LiftRequest

open Filter Set
open scoped Topology

/-- A projected chart whose last coordinate vanishes at all anchors
cannot serve as a calibrated nonzero transverse promotion, even on a
retested flag. The original ambient hits must first be recovered. -/
theorem not_calibrated_zero_ambient {X I Y J D : Endpoint source} {e r l d : ℕ}
    {C : Segment Y J D} {L : Layout C e r} (R : LiftRequest X I L)
    {b' : Space l} {p : Promotion l I.m I.k} {ξ : Fin e}
    (mode : R.mode = .promotion d b' p ξ)
    (zero : ∀ a, X.anchors.point a R.center.transverseIndex = 0) : ¬ R.Calibrated := by
  intro cal
  have vanishes : ∀ᶠ a in atTop, R.physicalWidth (R.referenceIndex a) = 0 := by
    filter_upwards [R.referenceIndex_strictMono.tendsto_atTop.eventually R.starts.project_anchors] with a ha
    have read := congrFun ha R.center.transverseIndex
    rw [R.retention.project_eq] at read
    simp only [coordinateSelector_apply,R.position_transverse] at read
    change R.physicalWidth (R.referenceIndex a) = X.anchors.point (R.clock (R.referenceIndex a)) R.center.transverseIndex at read
    exact read.trans (zero _)
  have lim : Tendsto (fun t => R.physicalWidth (R.referenceIndex t) / R.hitScale t) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (vanishes.mono fun t eq => by
      change 0 = R.physicalWidth (R.referenceIndex t) / R.hitScale t
      rw [eq,zero_div])
  unfold Calibrated at cal
  rw [mode] at cal
  have bad := tendsto_nhds_unique cal lim
  cases hs : p.sign <;> simp [lateralSign,hs] at bad

#print axioms not_calibrated_zero_ambient

end LiftRequest

#print axioms SectionOf.of_restrict

end Hilbert16.CleanRoom
