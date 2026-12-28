import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixBuild
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.PhysicalCompletedControl
import Hilbert16.CleanRoom.Tools.PhysicalIndependentControl
import Hilbert16.CleanRoom.Tools.PhysicalPairedProfileData
import Hilbert16.CleanRoom.Tools.PhysicalReplayGeometry
import Hilbert16.CleanRoom.Tools.PhysicalSelectedBounds
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
/-! # The whole fixed prefix profile of the paired replay -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X X' I I' E E' : Endpoint source} {B : Segment X I E} {C : Segment X' I' E'}
  {ρ ρ' : ℕ → ℝ} {t : ℕ → ℕ} {order : ℕ} {D : PrefixData I}
  {L : Layout B e r} {M : Layout C e r}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6000000 in
/-- The selected exact replay preserves the whole lower prefix
conditioning. The actual completed layouts and initial generator
rooms suffice to reconstruct all independent trial tests, so no
assumption of an initially stored ordinary block is needed. -/
theorem ReplayGeometry.controlled_replay (geo : B.ReplayGeometry C)
    (calculus : Packages.FormulaPacketClosure source)
    (control : L.Controlled D ρ order none) (regular : M.Regular)
    {u : ℕ → ℕ} (physical : X.SelectedFields X' u)
    {x : ℕ → Space (I.n+I.k)} {s : ℕ → ℕ} (initial : I.FieldsAt I' x s)
    (sel : E.SelectedFields E' t) (ht : StrictMono t)
    (changes : HEq C.changes B.changes) (position : HEq C.retention.position B.retention.position)
    (free : HEq C.retention.free B.retention.free) (map : HEq C.atStart B.atStart)
    (names : HEq (Factors.named I'.m I'.instructions) (Factors.named I.m I.instructions))
    (clock : u ∘ C.index = B.index ∘ t) (width : C.hitScale ρ' = B.hitScale ρ ∘ t)
    (unit : ∀ᶠ a in atTop, 0 < C.hitScale ρ' a ∧ C.hitScale ρ' a ≤ 1)
    (rec : HEq M.records L.records) (exo : HEq M.exogenous L.exogenous)
    (anchor : HEq M.anchor (L.anchor ∘ t)) (square : HEq M.square (L.square ∘ t))
    (domain : HEq M.domain (L.domain ∘ t)) (output : HEq M.output (L.output ∘ t)) :
    ∃ D' : PrefixData I', M.Controlled D' ρ' order none := by
  obtain ⟨hit,profile,recs,exos,bounds⟩ := control
  obtain ⟨D',agrees,generators,powers,trial,graph,inverse,records,extra,shape⟩ :=
    paired_profile_data calculus D profile.1 initial changes names
  have generatorRoom := generatorRoom_on_paired_fields profile.2.2.1 physical initial sel ht free map generators (congrFun powers 0) width
  have test : B.GeneratorsAt E ρ D := by
    simpa only [B.stage_last] using (profile.2.2.2.1 B.changes.length le_rfl).2
  have station : E.FieldsAt E' (E.anchors.point ∘ t) t := sel
  have suffixMap : HEq (E'.inputAt E' (Or.inl rfl)) (E.inputAt E (Or.inl rfl)) := by
    obtain ⟨W,H,rfl,_,_,_⟩ := sel
    rw [Endpoint.inputAt_refl,Endpoint.inputAt_refl]
  have tested := GeneratorsAt.on_paired_fields test initial sel ht station (Or.inl rfl) (Or.inl rfl) suffixMap generators width
  have length : C.changes.length = B.changes.length := by
    obtain ⟨W,H,rfl,_,_,_⟩ := initial
    rw [eq_of_heq changes]
  have done (j : ℕ) (hj : j ≤ C.changes.length) : C.Completed j ρ' order D' := by
    obtain ⟨y,v,receipt,p,p',h,h',prefixMap,suffixMap⟩ := geo.at_boundary initial changes j
    exact (profile.2.2.2.1 j (length ▸ hj)).1.on_paired_fields calculus physical initial sel ht receipt changes position free
      p p' prefixMap h h' suffixMap powers records extra clock width
  have newProfile : PrefixInvariant C D' ρ' order := PrefixInvariant.of_completed unit agrees regular.2.1 generatorRoom tested done
  have newRecs : List.ofFn M.records = D'.recordOrder D'.shape.length ∧ List.ofFn M.exogenous = D'.exogenousOrder D'.shape.length := by
    obtain ⟨W,H,rfl,_,_,_⟩ := initial
    rw [eq_of_heq rec,eq_of_heq exo,eq_of_heq records,eq_of_heq extra,shape]
    exact ⟨recs,exos⟩
  refine ⟨D',regular.1,newProfile,newRecs.1,newRecs.2,?_⟩
  rw [powers,shape,width]
  exact L.bounds_on_selected_maps physical t ht anchor square domain output bounds

#print axioms ReplayGeometry.controlled_replay

end Hilbert16.CleanRoom.Segment
