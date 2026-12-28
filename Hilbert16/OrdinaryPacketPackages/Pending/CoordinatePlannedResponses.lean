import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Coordinate.Core
import Hilbert16.OrdinaryPacketPackages.Coordinate.Evaluate
import Hilbert16.OrdinaryPacketPackages.Coordinate.Map
import Hilbert16.OrdinaryPacketPackages.Coordinate.Overlay
import Hilbert16.OrdinaryPacketPackages.Coordinate.Plan
import Hilbert16.OrdinaryPacketPackages.Coordinate.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateBounds
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateGrowth
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinatePlannedEstimates.Merge
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateTransition
import Hilbert16.OrdinaryPacketPackages.RequestRooms
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.FiniteChildIsolation.PieceFormula
/-! # Planned responses of the coordinate leaf -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-! ### Retyping an overlay family onto the base request -/

/-- `S.overlay Q` keeps `Q`'s ordinary room and numerical controls, so a test of the
overlay is a test of `Q` with the same path, ordinary jets and geometry. -/
private def retypeTest {S Q : PacketRequest m n k b}
    (T : PacketTest F n b (S.overlay Q)) : PacketTest F n b Q where
  path := T.path
  ordinary := T.ordinary
  workingAnchor := T.workingAnchor
  working_anchor_after_tuning := T.working_anchor_after_tuning
  geometry := T.geometry
  geometry_order := T.geometry_order
  side_weight_guard := T.side_weight_guard
  join_epsilon_guard := T.join_epsilon_guard
  full_ordinary_range := T.full_ordinary_range
  backstep_room := T.backstep_room
  path_backstep := T.path_backstep
  geometry_backstep := T.geometry_backstep

def retypeFamily {S Q : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b (S.overlay Q) ι) : ControlledPacketTests F b Q ι where
  test := fun i => retypeTest (A.test i)
  ordinary_forward_strip := A.ordinary_forward_strip
  ordinary_room_width := A.ordinary_room_width
  anchorFloor := A.anchorFloor
  anchor_floor := A.anchor_floor
  startFloor := A.startFloor
  start_floor := A.start_floor
  polylogBound := A.polylogBound
  polylog_bound := A.polylog_bound
  bufferBound := A.bufferBound
  buffer_bound := A.buffer_bound
  free_rules := A.free_rules
  cap_control := A.cap_control
  commonBound := A.commonBound
  commonBound_positive := A.commonBound_positive
  smallJets := A.smallJets
  threshold := A.threshold
  logarithm_comparisons := A.logarithm_comparisons
  speed_comparisons := A.speed_comparisons
  gap_comparisons := A.gap_comparisons
  speed_gap_comparisons := A.speed_gap_comparisons
  comparisons_diverge := A.comparisons_diverge
  ordinary_jet_bound := A.ordinary_jet_bound
  positive_jet_small := A.positive_jet_small
  backgroundControl := A.backgroundControl
  background_domain := A.background_domain
  background_value := A.background_value
  background_reference := A.background_reference
  background_bound := A.background_bound
  geometry_bound := A.geometry_bound
  geometry_error := A.geometry_error
  geometry_error_bound := A.geometry_error_bound
  individual_return := A.individual_return
  ordinary_derivative_taylor := A.ordinary_derivative_taylor
  ordinary_room_growth := let ⟨K, hK⟩ := A.ordinary_room_growth; ⟨K, fun i => hK i⟩
  ordinary_room_drift := let ⟨C, hC⟩ := A.ordinary_room_drift; ⟨C, fun i => hC i⟩

/-- The coordinate core keeps the flag atoms of `P`, so a flag seed on an overlay
test is a flag seed of `P` on the retyped test. -/
private def flagToCore {P : RealPacketField Tag F n b} {j : Fin n}
    {S Q : PacketRequest m n k b} {T : PacketTest F n b (S.overlay Q)}
    (E : PacketFlagEvaluation (coordinateCore P j) T) :
    PacketFlagEvaluation P.core (retypeTest T) where
  lift := E.lift
  root_lifts := E.root_lifts
  background := E.background
  logarithm := E.logarithm
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity := E.background_identity
  logarithm_identity := E.logarithm_identity
  cutoffDomain := E.cutoffDomain
  cutoff := E.cutoff

/-! ### Growth extensions of the coordinate preparation -/

private lemma coordinateSource_growthExtension {L R : PacketRequest m n k b}
    (h : L.GrowthExtension R) :
    (coordinateSource L).GrowthExtension (coordinateSource R) := by
  refine ⟨coordinateSource_mono h.refines, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h.retainedJoins
  · exact h.derivatives
  · exact h.maximumJoinEpsilon
  · exact h.normalizations
  · exact h.jetOrder
  · exact h.taylorOrder
  · exact h.backstep
  · exact h.angularBufferPowers
  · exact h.safeIntervalLength
  · exact h.collarWindowConstant

private lemma coordinatePrepare_growthExtension {L R : PacketRequest m n k b}
    (h : L.GrowthExtension R) :
    (coordinatePrepare L).GrowthExtension (coordinatePrepare R) := by
  have hS := coordinateSource_growthExtension h
  rcases h.refines with ⟨_, _, _, _, _, _, _, _, _, _, _, hs, hg, _⟩
  have hsmall : (ballRoom R.ordinary 1 one_pos).smaller ⊆ (ballRoom L.ordinary 1 one_pos).smaller := by
    rintro z ⟨hzs, hzb⟩
    exact ⟨hs hzs, hzb⟩
  have hlarge : (ballRoom R.ordinary 1 one_pos).larger ⊆ (ballRoom L.ordinary 1 one_pos).larger := by
    rintro z ⟨hzs, hzb⟩
    exact ⟨hg hzs, hzb⟩
  refine ⟨refines_requestWithRoom hS.refines (ballRoom L.ordinary 1 one_pos)
      (ballRoom R.ordinary 1 one_pos) hsmall hlarge, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hS.retainedJoins
  · exact hS.derivatives
  · exact hS.maximumJoinEpsilon
  · exact hS.normalizations
  · exact hS.jetOrder
  · exact hS.taylorOrder
  · exact hS.backstep
  · exact hS.angularBufferPowers
  · exact hS.safeIntervalLength
  · exact hS.collarWindowConstant

private lemma coordinateDemand_growthExtension (P : RealPacketField Tag F n b) (j : Fin n)
    (R : PacketRequest m n k b) :
    R.GrowthExtension (coordinatePreplan P j R).working :=
  ⟨(coordinatePreplan P j R).refines, rfl, Set.Subset.rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem coordinatePlan_truncation_source (P : RealPacketField Tag F n b) (j : Fin n)
    (R : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (coordinatePlan P j R).working.transitions) :
    (coordinatePlan P j R).truncation t ht =
      sourcePrefixTruncation (coordinateCore P j).tree t.sign t.band t.prefixValues t.budget :=
  rfl

/-! ### Flag formulas of the coordinate core -/

private def atomToCore {P : RealPacketField Tag F n b} {j : Fin n} :
    PacketAtom (coordinateCore P j) → PacketAtom P.core
  | .raw sign α => .raw sign α
  | .backgroundRaw l sign α => .backgroundRaw l sign α
  | .background sign band node => .background sign band node
  | .logarithm sign band node => .logarithm sign band node
  | .cutoff c => .cutoff c

private def formulaToCore {P : RealPacketField Tag F n b} {j : Fin n} :
    PacketFormula (coordinateCore P j) → PacketFormula P.core
  | .constant c => .constant c
  | .coordinate idx => .coordinate idx
  | .atom a => .atom (atomToCore a)
  | .add f g => .add (formulaToCore f) (formulaToCore g)
  | .mul f g => .mul (formulaToCore f) (formulaToCore g)
  | .inv f => .inv (formulaToCore f)
  | .exp f => .exp (formulaToCore f)
  | .differentiate slot f => .differentiate slot (formulaToCore f)

private theorem mem_atoms_formulaToCore {P : RealPacketField Tag F n b} {j : Fin n}
    (a : PacketAtom (coordinateCore P j)) (f : PacketFormula (coordinateCore P j))
    (ha : a ∈ f.atoms) : atomToCore a ∈ (formulaToCore f).atoms := by
  induction f with
  | constant c => cases ha
  | coordinate idx => cases ha
  | atom a' =>
    simp only [formulaToCore, PacketFormula.atoms, List.mem_singleton] at ha ⊢
    subst ha
    rfl
  | add f g ihf ihg =>
    simp only [formulaToCore, PacketFormula.atoms, List.mem_append] at ha ⊢
    rcases ha with ha | ha
    · exact Or.inl (ihf ha)
    · exact Or.inr (ihg ha)
  | mul f g ihf ihg =>
    simp only [formulaToCore, PacketFormula.atoms, List.mem_append] at ha ⊢
    rcases ha with ha | ha
    · exact Or.inl (ihf ha)
    · exact Or.inr (ihg ha)
  | inv f ih =>
    simp only [formulaToCore, PacketFormula.atoms] at ha ⊢
    exact ih ha
  | exp f ih =>
    simp only [formulaToCore, PacketFormula.atoms] at ha ⊢
    exact ih ha
  | differentiate slot f ih =>
    simp only [formulaToCore, PacketFormula.atoms] at ha ⊢
    exact ih ha

private theorem eval_formulaToCore {P : RealPacketField Tag F n b} {j : Fin n}
    (v : PacketAtom P.core → ComplexSpace (n + k) → ℂ)
    (f : PacketFormula (coordinateCore P j)) (x : ComplexSpace (n + k)) :
    (formulaToCore f).eval v x = f.eval (fun a => v (atomToCore a)) x := by
  induction f generalizing x with
  | constant c => rfl
  | coordinate idx => rfl
  | atom a => rfl
  | add f g ihf ihg =>
    simp only [PacketFormula.eval, formulaToCore]
    exact congrArg₂ HAdd.hAdd (ihf x) (ihg x)
  | mul f g ihf ihg =>
    simp only [PacketFormula.eval, formulaToCore]
    exact congrArg₂ HMul.hMul (ihf x) (ihg x)
  | inv f ih =>
    simp only [PacketFormula.eval, formulaToCore]
    exact congrArg Inv.inv (ih x)
  | exp f ih =>
    simp only [PacketFormula.eval, formulaToCore]
    exact congrArg Complex.exp (ih x)
  | differentiate slot f ih =>
    simp only [PacketFormula.eval, formulaToCore]
    have heq : (formulaToCore f).eval v = f.eval (fun a => v (atomToCore a)) := funext ih
    rw [heq]

private theorem regularAt_formulaToCore {P : RealPacketField Tag F n b} {j : Fin n}
    (v : PacketAtom P.core → ComplexSpace (n + k) → ℂ)
    (f : PacketFormula (coordinateCore P j)) (x : ComplexSpace (n + k)) :
    (formulaToCore f).RegularAt v x ↔ f.RegularAt (fun a => v (atomToCore a)) x := by
  induction f with
  | constant c => rfl
  | coordinate idx => rfl
  | atom a => rfl
  | add f g ihf ihg =>
    simp only [PacketFormula.RegularAt, formulaToCore]
    exact and_congr ihf ihg
  | mul f g ihf ihg =>
    simp only [PacketFormula.RegularAt, formulaToCore]
    exact and_congr ihf ihg
  | inv f ih =>
    simp only [PacketFormula.RegularAt, formulaToCore]
    have heq : (formulaToCore f).eval v x = f.eval (fun a => v (atomToCore a)) x :=
      eval_formulaToCore v f x
    exact and_congr ih (by rw [heq])
  | exp f ih =>
    simp only [PacketFormula.RegularAt, formulaToCore]
    exact ih
  | differentiate slot f ih =>
    simp only [PacketFormula.RegularAt, formulaToCore]
    exact ih

private theorem formulaToCore_sum {P : RealPacketField Tag F n b} {j : Fin n}
    (fs : List (PacketFormula (coordinateCore P j))) :
    formulaToCore (PacketFormula.sum fs) = PacketFormula.sum (fs.map formulaToCore) := by
  induction fs with
  | nil => rfl
  | cons head tail ih =>
    simp only [PacketFormula.sum, List.foldr_cons, List.map_cons]
    change PacketFormula.add (formulaToCore head) (formulaToCore (PacketFormula.sum tail)) =
      PacketFormula.add (formulaToCore head) (PacketFormula.sum (List.map formulaToCore tail))
    rw [ih]

private theorem formulaToCore_backgroundTransition {P : RealPacketField Tag F n b} {j : Fin n}
    (l : Fin m) (sign : Bool) (band : Fin m) (terms : List ℝ) :
    formulaToCore (PacketFormula.backgroundTransition (C := coordinateCore P j) l sign band terms) =
      PacketFormula.backgroundTransition (C := P.core) l sign band terms := by
  simp only [PacketFormula.backgroundTransition, PacketFormula.sub, PacketFormula.neg, formulaToCore]
  congr 1
  rw [formulaToCore_sum]
  congr 1
  induction terms with
  | nil => rfl
  | cons _ as ih =>
    simp only [PacketFormula.sum, List.foldr_cons, List.map_cons]
    exact congrArg₂ PacketFormula.add rfl ih

private theorem mem_sum_atoms {C : PacketCore Tag F n b} {fs : List (PacketFormula C)}
    {a : PacketAtom C} (ha : a ∈ (PacketFormula.sum fs).atoms) :
    ∃ f ∈ fs, a ∈ f.atoms := by
  induction fs with
  | nil =>
    simp only [PacketFormula.sum, List.foldr_nil, PacketFormula.atoms, List.not_mem_nil] at ha
  | cons f fs ih =>
    have ha' : a ∈ f.atoms ∨ a ∈ (PacketFormula.sum fs).atoms := by
      simpa [PacketFormula.sum, List.foldr_cons, PacketFormula.atoms, List.mem_append] using ha
    rcases ha' with hfa | hfs
    · exact ⟨f, List.mem_cons_self, hfa⟩
    · obtain ⟨g, hg, hga⟩ := ih hfs
      exact ⟨g, List.mem_cons_of_mem f hg, hga⟩

private theorem mem_atoms_backgroundTransition {C : PacketCore Tag F n b} {l : Fin m}
    {sign : Bool} {band : Fin m} {terms : List ℝ} {a : PacketAtom C}
    (ha : a ∈ (PacketFormula.backgroundTransition l sign band terms).atoms) :
    a = PacketAtom.background sign band l ∨ a = PacketAtom.logarithm sign band band ∨
      ∃ γ : ℝ, a = PacketAtom.backgroundRaw l sign (PacketLabel.child band 0 γ) := by
  unfold PacketFormula.backgroundTransition PacketFormula.sub PacketFormula.neg at ha
  rw [PacketFormula.atoms, List.mem_append] at ha
  rcases ha with ha | ha
  · rw [PacketFormula.atoms, List.mem_singleton] at ha
    exact Or.inl ha
  · simp only [PacketFormula.atoms, List.nil_append] at ha
    obtain ⟨f, hf, hfa⟩ := mem_sum_atoms ha
    obtain ⟨γ, -, rfl⟩ := List.mem_map.mp hf
    simp only [PacketFormula.atoms, List.mem_append, List.nil_append, List.mem_singleton] at hfa
    rcases hfa with hfa | hfa
    · exact Or.inr (Or.inl hfa)
    · exact Or.inr (Or.inr ⟨γ, hfa⟩)

private theorem backgroundTransition_not_raw {P : RealPacketField Tag F n b} {j : Fin n}
    {l : Fin m} {sign : Bool} {band : Fin m} {terms : List ℝ}
    {a : PacketAtom (coordinateCore P j)}
    (ha : a ∈ (PacketFormula.backgroundTransition (C := coordinateCore P j) l sign band terms).atoms)
    (sign' : Bool) (α : PacketLabel m) : a ≠ PacketAtom.raw sign' α := by
  intro heq
  rcases mem_atoms_backgroundTransition ha with h | h | ⟨γ, h⟩
  · rw [h] at heq
    cases heq
  · rw [h] at heq
    cases heq
  · rw [h] at heq
    cases heq

private theorem coord_atom_domain {P : RealPacketField Tag F n b} {j : Fin n}
    {R O : PacketRequest m n k b} (hPO : (coordinatePrepare R).Refines O)
    {T : PacketTest F n b O} (E : PacketEvaluation P.core T)
    (a : PacketAtom (coordinateCore P j)) :
    PacketAtom.domain (coordinateOverlayEvaluation P j hPO E) a =
      PacketAtom.domain
        (E.weaken (PacketRequest.overlay_refines_right ((coordinateRefines R).trans hPO)))
        (atomToCore a) := by
  cases a <;> rfl

private def formulaEvaluationToCoord {P : RealPacketField Tag F n b} {j : Fin n}
    {R O : PacketRequest m n k b} (hPO : (coordinatePrepare R).Refines O)
    {T : PacketTest F n b O} (E : PacketEvaluation P.core T)
    {f : PacketFormula P.core} {D : Set ℂ}
    (ev : FormulaEvaluation
      (E.weaken (PacketRequest.overlay_refines_right ((coordinateRefines R).trans hPO))) f D)
    {f' : PacketFormula (coordinateCore P j)} (heq : formulaToCore f' = f)
    (hflag : ∀ a ∈ f'.atoms, ∀ sign α, a ≠ PacketAtom.raw sign α) :
    FormulaEvaluation (coordinateOverlayEvaluation P j hPO E) f' D where
  atom_domains := by
    intro a ha
    have haQ := mem_atoms_formulaToCore a f' ha
    rw [heq] at haQ
    have hsub := ev.atom_domains (atomToCore a) haQ
    rw [coord_atom_domain hPO E a]
    exact hsub
  jet := ev.jet
  local_formula := by
    intro z hz
    obtain ⟨W, v, hW, hzW, hrep, hreg, hjet⟩ := ev.local_formula z hz
    refine ⟨W, fun a => v (atomToCore a), hW, hzW, ?_, ?_, ?_⟩
    · intro a ha
      have haQ := mem_atoms_formulaToCore a f' ha
      rw [heq] at haQ
      obtain ⟨r, htag, hdom, hval⟩ := hrep (atomToCore a) haQ
      cases a with
      | raw sign α => exact (hflag (PacketAtom.raw sign α) ha sign α rfl).elim
      | backgroundRaw l sign α => exact ⟨r, htag, hdom, hval⟩
      | background sign band node => exact ⟨r, htag, hdom, hval⟩
      | logarithm sign band node => exact ⟨r, htag, hdom, hval⟩
      | cutoff c => exact ⟨r, htag, hdom, hval⟩
    · intro x hx
      rw [← regularAt_formulaToCore v f' x, heq]
      exact hreg x hx
    · intro word
      rw [hjet word]
      have heval : (formulaToCore f').eval v = f'.eval (fun a => v (atomToCore a)) :=
        funext (eval_formulaToCore v f')
      rw [← heval, heq]

private def transportBackground {P : RealPacketField Tag F n b} {j : Fin n}
    {R O : PacketRequest m n k b} (hPO : (coordinatePrepare R).Refines O)
    {ι : Type} {A : ControlledPacketTests F b O ι}
    {E : ∀ i, PacketEvaluation P.core (A.test i)}
    {l : Fin m} {sign : Bool} {band : Fin m} {M : ℝ} {H : RateThreshold m} {K : ℝ}
    (U : UniformBackgroundTransition A E l sign band M H K) :
    UniformBackgroundTransition (coordinateOverlayFamily hPO A)
      (fun i => coordinateOverlayEvaluation P j hPO (E i)) l sign band M H K :=
  let hov := PacketRequest.overlay_refines_right ((coordinateRefines R).trans hPO)
  let Uw := U.weaken hov rfl
  { truncation := Uw.truncation
    cutoff_positive := Uw.cutoff_positive
    truncation_terms := Uw.truncation_terms
    evaluation := fun i =>
      formulaEvaluationToCoord hPO (E i) (Uw.evaluation i)
        (formulaToCore_backgroundTransition l sign band Uw.truncation.terms.toList)
        (fun _ ha sign' α => backgroundTransition_not_raw ha sign' α)
    estimate := Uw.estimate
    zero_child := Uw.zero_child }

/-! ### The planned response -/

/-- The families of a coordinate plan on which planned responses are asked: those whose base
family (the same tests on the base plan of the prepared request) the base data asks.
Source: 04-calculus.tex:46–52. -/
def coordinateFamilyRooms (P : RealPacketField Tag F n b) (j : Fin n)
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (coordinatePlan P j R).working ι) : Prop :=
  P.data.familyRooms (coordinatePrepare (coordinatePreplan P j R).working) ι (retypeFamily A)

/-- The parent flag seeds on the actual retyped coordinate family. -/
def coordinateBaseFlags (P : RealPacketField Tag F n b) (j : Fin n)
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (coordinatePlan P j R).working ι)
    (E : ∀ i, PacketFlagEvaluation (coordinateCore P j) (A.test i)) :
    ∀ i, PacketFlagEvaluation P.core ((retypeFamily A).test i) :=
  fun i => flagToCore (P := P) (j := j) (E i)

/-- The literal parent response used by the coordinate leaf, on its prepared
request and retyped input family. Source: 04-calculus.tex:46–77,93–127. -/
def coordinateBaseResponse (P : RealPacketField Tag F n b) (j : Fin n)
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (coordinatePlan P j R).working ι)
    (hA : A.Covers (coordinatePlan P j R).comparisons) (hr : coordinateFamilyRooms P j R ι A)
    (E : ∀ i, PacketFlagEvaluation (coordinateCore P j) (A.test i)) :
    FlagPacketResponse (retypeFamily A) (coordinateBaseFlags P j R ι A E) :=
  P.data.planned_response (coordinatePrepare (coordinatePreplan P j R).working) ι
    (retypeFamily A) hA hr (coordinateBaseFlags P j R ι A E)

/-- Retention of the parent response's common source and join metadata,
geometry constants, room starts and every collar on the same coordinate response.
These are relative identities, not an independent source floor or admission.
Source: 03-separation.tex:174–204; 04-calculus.tex:93–127,407–452. -/
def CoordinateResponseMetadata (P : RealPacketField Tag F n b) (j : Fin n)
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (coordinatePlan P j R).working ι)
    (hA : A.Covers (coordinatePlan P j R).comparisons) (hr : coordinateFamilyRooms P j R ι A)
    (E : ∀ i, PacketFlagEvaluation (coordinateCore P j) (A.test i))
    (resp : FlagPacketResponse A E) : Prop :=
  resp.bounds.sourcePrecision = (coordinateBaseResponse P j R ι A hA hr E).bounds.sourcePrecision ∧
  resp.bounds.joinPrecision = (coordinateBaseResponse P j R ι A hA hr E).bounds.joinPrecision ∧
  resp.bounds.joinWeight = (coordinateBaseResponse P j R ι A hA hr E).bounds.joinWeight ∧
  resp.bounds.joinReserve = (coordinateBaseResponse P j R ι A hA hr E).bounds.joinReserve ∧
  (∀ i, (resp.family.test i).geometry.constant =
    ((coordinateBaseResponse P j R ι A hA hr E).family.test i).geometry.constant) ∧
  (∀ i sign band, ((resp.family.test i).geometry.room sign band).start =
    (((coordinateBaseResponse P j R ι A hA hr E).family.test i).geometry.room sign band).start) ∧
  (∀ i sign band u, ((resp.family.test i).geometry.room sign band).collarWidth u =
    (((coordinateBaseResponse P j R ι A hA hr E).family.test i).geometry.room sign band).collarWidth u)

private structure CoordinateResponseWitness (P : RealPacketField Tag F n b) (j : Fin n)
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (coordinatePlan P j R).working ι)
    (hA : A.Covers (coordinatePlan P j R).comparisons) (hr : coordinateFamilyRooms P j R ι A)
    (E : ∀ i, PacketFlagEvaluation (coordinateCore P j) (A.test i)) where
  resp : FlagPacketResponse A E
  transition_truncation : ∀ t ht,
    ((resp.bounds.transition t ht).truncation) = (coordinatePlan P j R).truncation t ht
  background_truncation : ∀ l sign (band : Fin m) t ht matchAt,
    ((resp.bounds.background_transition l sign band t ht matchAt).truncation) =
      (coordinatePlan P j R).backgroundTruncation l sign band t ht matchAt
  growth : ∀ L : PacketRequest m n k b, L.GrowthExtension R →
    PacketLabelGrowth resp.family resp.evaluation L
      ((coordinateMap P j).growthTransport L
        (P.data.uniform_forward_anchors.growthBound ((coordinateMap P j).prepare L)))
  metadata : CoordinateResponseMetadata P j R ι A hA hr E resp

open CoordinatePlannedEstimates in
private def coordinateResponseWitness (P : RealPacketField Tag F n b) (j : Fin n)
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (coordinatePlan P j R).working ι)
    (hA : A.Covers (coordinatePlan P j R).comparisons) (hr : coordinateFamilyRooms P j R ι A)
    (E : ∀ i, PacketFlagEvaluation (coordinateCore P j) (A.test i)) :
    CoordinateResponseWitness P j R ι A hA hr E := by
  let S0 := (coordinatePreplan P j R).working
  let Rsrc := coordinatePrepare S0
  let basePlan := P.data.plan Rsrc
  let Q := basePlan.working
  let hPO : (coordinatePrepare S0).Refines Q := basePlan.refines
  let A0 : ControlledPacketTests F b Q ι := retypeFamily A
  let E0 : ∀ i, PacketFlagEvaluation P.core (A0.test i) := coordinateBaseFlags P j R ι A E
  have hcov : A0.Covers basePlan.comparisons := hA
  let base := coordinateBaseResponse P j R ι A hA hr E
  let fam := coordinateOverlayFamily hPO base.family
  let ev : ∀ i, PacketEvaluation (coordinateCore P j) (fam.test i) :=
    fun i => coordinateOverlayEvaluation P j hPO (base.evaluation i)
  let transport := coordinate_boundsOfBase_numerical P j ι S0 Q hPO base.family base.evaluation base.bounds
  let B' := transport.choose
  let H0 := base.bounds.threshold
  let K0 := base.bounds.constant
  let H := mergedThreshold B'.threshold H0
  let Kc := max B'.constant K0
  have hdiv0 : ∀ i e, e ∈ H0.comparisons → Tendsto (e.1.eval (fam.test i).path) atTop atTop :=
    fun i e he => base.bounds.comparisons_diverge i e he
  have hexpr0 : ∀ e ∈ H0.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1 :=
    fun e he => base.bounds.threshold_expressions e he
  let hex : ∀ t (ht : t ∈ S0.transitions),
      ∃ U : UniformTransition fam ev t H Kc,
        U.truncation = sourcePrefixTruncation (coordinateCore P j).tree t.sign t.band
          t.prefixValues t.budget :=
    fun t ht => coordinate_uniformTransition P j hPO base.family base.evaluation t ht H
      (K := Kc) (le_of_lt (lt_max_of_lt_left B'.constant_positive))
      (fun i z hz => base.bounds.coverage i z ⟨hz.1, ready_right hz.2⟩)
  let background : ∀ l sign (band : Fin m) t, t ∈ (coordinatePlan P j R).working.transitions →
      t.Matches sign band 0 →
      UniformBackgroundTransition fam ev l sign band t.budget H Kc :=
    fun l sign band t ht matchAt =>
      let htQ := (coordinatePreplan_refines_base P j R).2.2.2.2.2.2.1 t ht
      strengthenBackground (transportBackground hPO (base.bounds.background_transition l sign band t htQ matchAt))
        (fun _ _ hr => ready_right hr) (le_max_right _ _)
  let bounds : DifferentiatedPacketBounds fam ev :=
    mergedDifferentiated B' H0 K0 hdiv0 hexpr0 (fun t ht => (hex t ht).choose) background
  have rooms (i : ι) (sign : Bool) (l : Fin m) :
      (fam.test i).geometry.room sign l = (base.family.test i).geometry.room sign l :=
    (base.family.test i).weaken_room_of_backstep
      (PacketRequest.overlay_refines_right ((coordinateRefines S0).trans hPO)) rfl sign l
  let resp : FlagPacketResponse A E :=
    { family := fam
      evaluation := ev
      bounds := bounds
      same_inputs := base.same_inputs
      domain_subset := fun i sign l => by rw [rooms]; exact base.domain_subset i sign l
      side_weight := base.side_weight
      side_power := base.side_power
      epsilon := base.epsilon
      contours := fun i sign l u => by rw [rooms]; exact base.contours i sign l u
      side_defining := fun i sign l z => by rw [rooms]; exact base.side_defining i sign l z
      cutoff_overlap := base.cutoff_overlap
      threshold := base.threshold
      seed_coverage := fun i z hz => (base.seed_coverage i z hz).weaken
        (PacketRequest.overlay_refines_right ((coordinateRefines S0).trans hPO))
      threshold_expressions := base.threshold_expressions
      retained_threshold_expressions := base.retained_threshold_expressions
      family_threshold_expressions := base.family_threshold_expressions
      family_ready := base.family_ready
      family_logarithm := fun i sign l z => by rw [rooms]; exact base.family_logarithm i sign l z
      full_forward_ray := fun i u hu hr sign => by
        rw [rooms]
        exact base.full_forward_ray i u hu hr sign
      lifts := base.lifts }
  refine ⟨resp, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact (hex t ht).choose_spec
  · intro l sign band t ht matchAt
    exact P.data.planned_background Rsrc ι A0 hcov hr E0 l sign band t
      ((coordinatePreplan_refines_base P j R).2.2.2.2.2.2.1 t ht) matchAt
  · intro L hL
    have hS : R.GrowthExtension S0 := coordinateDemand_growthExtension P j R
    have hLS : L.GrowthExtension S0 := hL.trans hS
    have hprep : (coordinatePrepare L).GrowthExtension Rsrc :=
      coordinatePrepare_growthExtension hLS
    have hlab := P.data.planned_growth Rsrc ι A0 hcov hr E0 (coordinatePrepare L) hprep
    exact coordinate_growthOfBase P j ι S0 Q hPO base.family base.evaluation L
      (P.data.uniform_forward_anchors.growthBound (coordinatePrepare L)) hLS hlab
  · exact ⟨transport.choose_spec.2.2.1, transport.choose_spec.2.1,
      transport.choose_spec.2.2.2.1, transport.choose_spec.2.2.2.2.1,
      fun _ => rfl, fun i sign l => congrArg BandRoom.start (rooms i sign l), fun _ _ _ _ => rfl⟩

/-- Every controlled family of a coordinate plan covering its comparisons,
seeded by retained determinations, has a narrowed response whose transitions use
the plan truncations (the coordinate tree truncations of the source plan and
the background truncations of the base plan) and whose labels of every growth
extension `L` grow at `|K| + coordinateGrowthConst b j` with
`K = P.data.uniform_forward_anchors.growthBound (coordinatePrepare L)`.
Source: 03-separation.tex:78–105; 04-calculus.tex:46–77,93–96,108–122,210–285. -/
theorem coordinate_plannedResponses (P : RealPacketField Tag F n b) (j : Fin n) :
    ∃ resp : ∀ (R : PacketRequest m n k b) (ι : Type)
        (A : ControlledPacketTests F b (coordinatePlan P j R).working ι),
        A.Covers (coordinatePlan P j R).comparisons → coordinateFamilyRooms P j R ι A →
        ∀ E : ∀ i, PacketFlagEvaluation (coordinateCore P j) (A.test i), FlagPacketResponse A E,
      (∀ R ι A h hr E t ht, ((resp R ι A h hr E).bounds.transition t ht).truncation =
        (coordinatePlan P j R).truncation t ht) ∧
      (∀ R ι A h hr E l sign i t ht matchAt,
        ((resp R ι A h hr E).bounds.background_transition l sign i t ht matchAt).truncation =
          (coordinatePlan P j R).backgroundTruncation l sign i t ht matchAt) ∧
      (∀ R ι A h hr E (L : PacketRequest m n k b), L.GrowthExtension R →
        PacketLabelGrowth (resp R ι A h hr E).family (resp R ι A h hr E).evaluation L
          ((coordinateMap P j).growthTransport L
            (P.data.uniform_forward_anchors.growthBound ((coordinateMap P j).prepare L)))) := by
  refine ⟨fun R ι A hA hr E => (coordinateResponseWitness P j R ι A hA hr E).resp, ?_, ?_, ?_⟩
  · intro R ι A hA hr E t ht
    exact (coordinateResponseWitness P j R ι A hA hr E).transition_truncation t ht
  · intro R ι A hA hr E l sign i t ht matchAt
    exact (coordinateResponseWitness P j R ι A hA hr E).background_truncation l sign i t ht matchAt
  · intro R ι A hA hr E L hL
    exact (coordinateResponseWitness P j R ι A hA hr E).growth L hL

/-- One coordinate response function retains the parent's quantitative
metadata together with all planned transition, background and growth laws.
Source: 03-separation.tex:174–204; 04-calculus.tex:46–77,93–127,407–452. -/
theorem coordinate_plannedResponses_numerical (P : RealPacketField Tag F n b) (j : Fin n) :
    ∃ resp : ∀ (R : PacketRequest m n k b) (ι : Type)
        (A : ControlledPacketTests F b (coordinatePlan P j R).working ι),
        A.Covers (coordinatePlan P j R).comparisons → coordinateFamilyRooms P j R ι A →
        ∀ E : ∀ i, PacketFlagEvaluation (coordinateCore P j) (A.test i), FlagPacketResponse A E,
      (∀ R ι A h hr E t ht, ((resp R ι A h hr E).bounds.transition t ht).truncation =
        (coordinatePlan P j R).truncation t ht) ∧
      (∀ R ι A h hr E l sign i t ht matchAt,
        ((resp R ι A h hr E).bounds.background_transition l sign i t ht matchAt).truncation =
          (coordinatePlan P j R).backgroundTruncation l sign i t ht matchAt) ∧
      (∀ R ι A h hr E (L : PacketRequest m n k b), L.GrowthExtension R →
        PacketLabelGrowth (resp R ι A h hr E).family (resp R ι A h hr E).evaluation L
          ((coordinateMap P j).growthTransport L
            (P.data.uniform_forward_anchors.growthBound ((coordinateMap P j).prepare L)))) ∧
      (∀ R ι A h hr E, CoordinateResponseMetadata P j R ι A h hr E (resp R ι A h hr E)) :=
  ⟨fun R ι A h hr E => (coordinateResponseWitness P j R ι A h hr E).resp,
    fun R ι A h hr E t ht => (coordinateResponseWitness P j R ι A h hr E).transition_truncation t ht,
    fun R ι A h hr E l sign i t ht matchAt =>
      (coordinateResponseWitness P j R ι A h hr E).background_truncation l sign i t ht matchAt,
    fun R ι A h hr E L hL => (coordinateResponseWitness P j R ι A h hr E).growth L hL,
    fun R ι A h hr E => (coordinateResponseWitness P j R ι A h hr E).metadata⟩

end Hilbert16.OrdinaryPacketPackages
