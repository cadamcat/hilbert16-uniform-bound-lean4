import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AdmittedGraphSamples
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ChildIndex
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ImplicitTailAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.InsertOwning
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.GraphSampleGerms
import Hilbert16.CleanRoom.Calculus.PulledBackRaws
import Hilbert16.CleanRoom.Calculus.PulledBackRawsContract
/-! # The old coefficient germ of an arbitrary pulled-back raw -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

private theorem localInclusion_trans {T : Type} {d : ℕ} {a b c : LiftedFunction T d}
    (first : LocalLiftedInclusion a b) (next : LocalLiftedInclusion b c) : LocalLiftedInclusion a c where
  represented r x hit := by
    obtain ⟨U, s, openU, xU, left, mid, rs, u⟩ := first.represented r x hit
    obtain ⟨V, t, openV, xV, _, right, st, v⟩ := next.represented s x (mid xU)
    exact ⟨U ∩ V, t, openU.inter openV, ⟨xU, xV⟩, inter_subset_left.trans left,
      inter_subset_right.trans right, st.trans rs, fun y hy => (u hy.1).trans (v hy.2)⟩

private def rawRemainder {m : ℕ} (label : PacketLabel m) (depth : ℕ) : PacketLabel m :=
  ⟨label.1, fun i => if i.val < depth then 0 else label.2 i⟩

private def rawPrefix {m : ℕ} (label : PacketLabel m) (depth : ℕ) (fits : depth ≤ label.1.val) : Space depth :=
  fun i => label.2 ⟨i.val, i.isLt.trans_le fits⟩

private theorem rawRemainder_zero {m : ℕ} (label : PacketLabel m) : rawRemainder label 0 = label := by
  apply Sigma.ext rfl
  apply heq_of_eq
  funext i
  simp [rawRemainder]

private theorem rawRemainder_full {m : ℕ} (label : PacketLabel m) :
    rawRemainder label label.1.val = ⟨label.1, 0⟩ := by
  refine Sigma.ext (by rfl) (heq_of_eq ?_)
  funext i
  show (if i.val < label.1.val then (0 : ℝ) else label.2 i) = 0
  exact if_pos i.isLt

private theorem rawRemainder_insert {m : ℕ} (label : PacketLabel m) (j : Fin m) (fits : j.val < label.1.val) :
    PacketLabel.insertOwning j (label.2 ⟨j.val, fits⟩) (rawRemainder label (j.val + 1)) =
      rawRemainder label j.val := by
  refine Sigma.ext (by rfl) (heq_of_eq ?_)
  funext i
  by_cases same : i.val = j.val
  · have eq : i = ⟨j.val, fits⟩ := Fin.ext same
    subst i
    simp [PacketLabel.insertOwning, rawRemainder]
  · by_cases below : i.val < j.val
    · have also : i.val < j.val + 1 := Nat.lt_succ_of_lt below
      simp [PacketLabel.insertOwning, rawRemainder, same, below, also]
    · have also : ¬ i.val < j.val + 1 := by omega
      simp [PacketLabel.insertOwning, rawRemainder, same, below, also]

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {system : RealSquarePacketSystem P}
  {room : PacketRealImplicitRoom system} {branch : RealOrdinaryBranch room.problem}
  {graph : LiftedImplicitGraph system room branch} {tails : AmbientCoefficientTails system}
  {basis : OldImplicitTailBasis system} {L : OldImplicitTailLibrary system tails basis}

private theorem graft_through_prefix (A : ImplicitTailAtlases L graph)
    (first : {i : L.Index // L.start i = 0}) (sign : Bool) (label : PacketLabel m)
    (depth : ℕ) (fits : depth ≤ label.1.val) :
    let tail := implicitTailAtPrefix L first depth (fits.trans (Nat.le_of_lt_succ label.1.isLt))
      (rawPrefix label depth fits)
    LocalLiftedInclusion ((A.atlas first.val).raw sign label)
      ((A.atlas tail.val).raw sign (rawRemainder label depth)) ∧
    LocalLiftedInclusion ((A.atlas tail.val).raw sign (rawRemainder label depth))
      ((A.atlas first.val).raw sign label) := by
  induction depth with
  | zero =>
    change LocalLiftedInclusion ((A.atlas first.val).raw sign label)
      ((A.atlas first.val).raw sign (rawRemainder label 0)) ∧
      LocalLiftedInclusion ((A.atlas first.val).raw sign (rawRemainder label 0))
        ((A.atlas first.val).raw sign label)
    rw [rawRemainder_zero]
    let f := (A.atlas first.val).raw sign label
    have same : LocalLiftedInclusion f f :=
      ⟨fun r x hx => ⟨f.domain r, r, f.domain_open r, hx, Subset.rfl, Subset.rfl, rfl, fun _ _ => rfl⟩⟩
    exact ⟨same, same⟩
  | succ d ih =>
    have prior := Nat.le_of_succ_le fits
    have jLabel : d < label.1.val := Nat.lt_of_succ_le fits
    let j : Fin m := ⟨d, jLabel.trans_le (Nat.le_of_lt_succ label.1.isLt)⟩
    let old := implicitTailAtPrefix L first d (prior.trans (Nat.le_of_lt_succ label.1.isLt))
      (rawPrefix label d prior)
    have start : L.start old.val = j.castSucc := old.property
    let a := label.2 ⟨d, jLabel⟩
    let after := rawRemainder label (d + 1)
    have valid : IsLaterTailLabel (owningTailStart j) after := by
      refine ⟨fits, fun i hi => ?_⟩
      have below : i.val < d + 1 := hi
      show (if i.val < d + 1 then (0 : ℝ) else label.2 i) = 0
      exact if_pos below
    have join := A.graft_to old.val sign j start a after valid
    have back := A.graft_from old.val sign j start a after valid
    rw [rawRemainder_insert label j jLabel] at join back
    exact ⟨localInclusion_trans (ih prior).1 join, localInclusion_trans back (ih prior).2⟩

/-- An old tag reads a graph mark at a depth by sheets: it has the primitive determination of
the mark, and in the first band it is the erased mark itself.
Source: `04-calculus.tex:816–817,839–846,998–1004`. -/
def OldSheetAt (graph : LiftedImplicitGraph system room branch) (depth : Fin (m + 1))
    (lift : graph.Lift) (t : Tag) : Prop :=
  system.context.primitiveLift t = graph.primitiveLift lift ∧
    (depth = system.context.firstBand.castSucc → t = graph.erase lift)

/-- The erased mark reads the mark by sheets. -/
theorem OldSheetAt.erase (graph : LiftedImplicitGraph system room branch) (depth : Fin (m + 1))
    (lift : graph.Lift) : OldSheetAt graph depth lift (graph.erase lift) :=
  ⟨rfl, fun _ => rfl⟩

/-- A new lifted function is locally an old one composed with a graph, read by old sheets:
near each point of each representative it is an old representative, at an old tag admissible
for its own tag, composed with a graph representative of the same tag. -/
def LocalSheetInclusion {Lift : Type} (levels : LiftedVectorFunction Lift (n + k) q)
    (admissible : Lift → Tag → Prop) (current : LiftedFunction Lift (n + k))
    (old : LiftedFunction Tag ((n + q) + k)) : Prop :=
  ∀ r x, x ∈ current.domain r →
    ∃ (a : VectorRepresentativeAt levels (current.tag r) x) (t : Tag)
      (o : RepresentativeAt old t (ordinaryGraphInput x a.value)),
      admissible (current.tag r) t ∧
        current.value r =ᶠ[𝓝 x]
          fun z => old.value o.representative (ordinaryGraphInput z (levels.value a.representative z))

/-- A local inclusion followed by a sheet inclusion is a sheet inclusion. -/
theorem LocalSheetInclusion.of_inclusion {Lift : Type} {levels : LiftedVectorFunction Lift (n + k) q}
    {admissible : Lift → Tag → Prop} {current next : LiftedFunction Lift (n + k)}
    {old : LiftedFunction Tag ((n + q) + k)}
    (first : LocalLiftedInclusion current next) (sheets : LocalSheetInclusion levels admissible next old) :
    LocalSheetInclusion levels admissible current old := by
  intro r x hx
  obtain ⟨U, s, openU, xU, _, mid, tag, agree⟩ := first.represented r x hx
  obtain ⟨a, t, o, adm, germ⟩ := sheets s x (mid xU)
  refine ⟨⟨a.representative, a.contains, a.same_lift.trans tag⟩, t, o, by rw [← tag]; exact adm, ?_⟩
  exact (Filter.eventuallyEq_of_mem (openU.mem_nhds xU) agree).trans germ

/-- A representative of a sheet-included raw reads, on any graph representative of the same
mark, an old raw at an admissible old tag. -/
theorem RawGermOnGraph.of_sheetInclusion {Lift : Type} {levels : LiftedVectorFunction Lift (n + k) q}
    {admissible : Lift → Tag → Prop} {old : LiftedFunction Tag ((n + q) + k)}
    {current : LiftedFunction Lift (n + k)}
    (included : LocalSheetInclusion levels admissible current old)
    {lift : Lift} {x : ComplexSpace (n + k)}
    (sheet : VectorRepresentativeAt levels lift x) (actual : RepresentativeAt current lift x) :
    ∃ t, admissible lift t ∧ RawGermOnGraph (fun _ => t) old current sheet actual := by
  obtain ⟨a, t, o, adm, germ⟩ := included actual.representative x actual.contains
  have sameMark : levels.tag a.representative = lift := a.same_lift.trans actual.same_lift
  have same : levels.value a.representative =ᶠ[𝓝 x] levels.value sheet.representative := by
    filter_upwards [(levels.domain_open a.representative).mem_nhds a.contains,
      (levels.domain_open sheet.representative).mem_nhds sheet.contains] with y onA onSheet
    exact levels.overlap a.representative sheet.representative (sameMark.trans sheet.same_lift.symm)
      ⟨onA, onSheet⟩
  have point : ordinaryGraphInput x a.value = ordinaryGraphInput x sheet.value :=
    congrArg (ordinaryGraphInput x) same.self_of_nhds
  refine ⟨t, by rw [← actual.same_lift]; exact adm,
    ⟨o.representative, point ▸ o.contains, o.same_lift⟩, ?_⟩
  filter_upwards [germ, same] with y hy agree
  exact hy.trans (congrArg (fun z => old.value o.representative (ordinaryGraphInput y z)) agree)

/-- Recursively grafted raws use the old coefficient selected by their entire prefix, at that
label's depth on the solved graph, read by old sheets of the mark's primitive determination
(the erased mark itself in the first band). This also covers a terminal coefficient
whose actual owner is an earlier fringe.
Source: `04-calculus.tex:816–817,839–846,1012–1048,1068–1105`. -/
theorem ImplicitTailAtlases.raw_to_selectedOld (A : ImplicitTailAtlases L graph)
    (first : {i : L.Index // L.start i = 0}) (sign : Bool) (label : PacketLabel m) :
    LocalSheetInclusion (graph.atDepth sign label.1) (OldSheetAt graph label.1)
      ((A.atlas first.val).raw sign label) (pulledOldRaw L first sign label) := by
  let tail := implicitTailAtPrefix L first label.1.val (Nat.le_of_lt_succ label.1.isLt) label.2
  have start : L.start tail.val = label.1 := Fin.ext (congrArg Fin.val tail.property)
  have included := (graft_through_prefix A first sign label label.1.val le_rfl).1
  have inTail : LocalLiftedInclusion ((A.atlas first.val).raw sign label)
      ((A.atlas tail.val).raw sign (rawRemainder label label.1.val)) := included
  rw [rawRemainder_full] at inTail
  have atDepth : ∀ (s : Fin (m + 1)), L.start tail.val = s →
      LocalSheetInclusion (graph.atDepth sign s) (OldSheetAt graph s)
        ((A.atlas tail.val).raw sign ⟨s, 0⟩) ((L.atlas tail.val).raw sign ⟨L.start tail.val, 0⟩) := by
    intro s hs
    subst hs
    intro ρ y hy
    obtain ⟨a, t, o, primitive, firstBand, germ⟩ := A.root_to tail.val sign ρ y hy
    exact ⟨a, t, o, ⟨primitive, firstBand⟩, germ⟩
  exact LocalSheetInclusion.of_inclusion inTail (atDepth label.1 start)

/-- A representative of the pulled-back raw reads the old scalar on any
representative of the same graph mark. Source: `04-calculus.tex:95–109,998–1009,1068–1076`. -/
theorem RawGermOnGraph.of_localInclusion {Lift : Type} {levels : LiftedVectorFunction Lift (n + k) q}
    {erase : Lift → Tag} {old : LiftedFunction Tag ((n + q) + k)} {current : LiftedFunction Lift (n + k)}
    (included : LocalLiftedInclusion current (levels.pullback erase old))
    {lift : Lift} {x : ComplexSpace (n + k)}
    (sheet : VectorRepresentativeAt levels lift x) (actual : RepresentativeAt current lift x) :
    RawGermOnGraph erase old current sheet actual := by
  obtain ⟨U, r, opens, atU, _, valid, tag, models⟩ :=
    included.represented actual.representative x actual.contains
  have hit := valid atU
  have sameMark : levels.tag r.graph = lift := tag.trans actual.same_lift
  have same : levels.value r.graph =ᶠ[𝓝 x] levels.value sheet.representative := by
    filter_upwards [(levels.domain_open r.graph).mem_nhds hit.1,
      (levels.domain_open sheet.representative).mem_nhds sheet.contains] with y onRaw onSheet
    exact levels.overlap r.graph sheet.representative (sameMark.trans sheet.same_lift.symm) ⟨onRaw, onSheet⟩
  have point : levels.graphInput r.graph x = ordinaryGraphInput x sheet.value :=
    congrArg (ordinaryGraphInput x) same.self_of_nhds
  refine ⟨⟨r.scalar, point ▸ hit.2, r.same_lift.trans (congrArg erase sameMark)⟩, ?_⟩
  filter_upwards [opens.mem_nhds atU, same] with y hy agree
  exact (models hy).trans (congrArg (fun z => old.value r.scalar (ordinaryGraphInput y z)) agree)

/-- A paid raw sample on the apparatus's selected mark reads the exact old prefix
coefficient composed with the corresponding graph germ, at an old tag reading the mark by
sheets. Source: `04-calculus.tex:816–817,839–846,1012–1048,1068–1105`. -/
theorem ImplicitTailAtlases.selectedRaw_at_sample (A : ImplicitTailAtlases L graph)
    (first : {i : L.Index // L.start i = 0}) (Z : PacketCore graph.Lift F n b)
    (sign : Bool) (label : PacketLabel m)
    (included : LocalLiftedInclusion (Z.raw sign label) ((A.atlas first.val).raw sign label))
    {lift : graph.Lift} {x : ComplexSpace (n + k)}
    (sheet : VectorRepresentativeAt (graph.atDepth sign label.1) lift x)
    (actual : RepresentativeAt (Z.raw sign label) lift x) :
    ∃ old, OldSheetAt graph label.1 lift old ∧
      RawGermOnGraph (fun _ => old) (pulledOldRaw L first sign label) (Z.raw sign label) sheet actual :=
  RawGermOnGraph.of_sheetInclusion
    (LocalSheetInclusion.of_inclusion included (ImplicitTailAtlases.raw_to_selectedOld A first sign label))
    sheet actual

/-- The paid raw determines a representative of the graph itself, with the same mark at the
depth of its complete prefix, and an old tag reading the mark by sheets. Source:
`04-calculus.tex:816–817,839–846,1012–1048,1068–1105`. -/
theorem ImplicitTailAtlases.selectedRaw_with_sheet (A : ImplicitTailAtlases L graph)
    (first : {i : L.Index // L.start i = 0}) (Z : PacketCore graph.Lift F n b)
    (sign : Bool) (label : PacketLabel m)
    (included : LocalLiftedInclusion (Z.raw sign label) ((A.atlas first.val).raw sign label))
    {lift : graph.Lift} {x : ComplexSpace (n + k)} (actual : RepresentativeAt (Z.raw sign label) lift x) :
    ∃ (sheet : VectorRepresentativeAt (graph.atDepth sign label.1) lift x) (old : Tag),
      OldSheetAt graph label.1 lift old ∧
      RawGermOnGraph (fun _ => old) (pulledOldRaw L first sign label) (Z.raw sign label) sheet actual := by
  have compare := LocalSheetInclusion.of_inclusion included
    (ImplicitTailAtlases.raw_to_selectedOld A first sign label)
  obtain ⟨a, _, _, _, _⟩ := compare actual.representative x actual.contains
  let sheet : VectorRepresentativeAt (graph.atDepth sign label.1) lift x :=
    ⟨a.representative, a.contains, a.same_lift.trans actual.same_lift⟩
  obtain ⟨old, adm, germ⟩ := RawGermOnGraph.of_sheetInclusion compare sheet actual
  exact ⟨sheet, old, adm, germ⟩

/-- An old coefficient of an admitted root supplies the recursively grafted raw at its
own graph mark. The entire prefix is fixed before the root and coefficient sample.
Source: `04-calculus.tex:95–109,971–1048,1068–1105`. -/
theorem ImplicitTailAtlases.selectedRaw_of_old_sample (A : ImplicitTailAtlases L graph)
    (first : {i : L.Index // L.start i = 0}) (sign : Bool) (label : PacketLabel m)
    {lift : graph.Lift} {x : ComplexSpace (n + k)}
    (sample : AdmittedImplicitGraphSample graph sign label.1 lift x)
    (old : RepresentativeAt (pulledOldRaw L first sign label) (graph.erase lift)
      (ordinaryGraphInput x sample.representative.value)) :
    ∃ r : RepresentativeAt ((A.atlas first.val).raw sign label) lift x,
      RawGermOnGraph graph.erase (pulledOldRaw L first sign label)
        ((A.atlas first.val).raw sign label) sample.representative r := by
  let tail := implicitTailAtPrefix L first label.1.val (Nat.le_of_lt_succ label.1.isLt) label.2
  have start : L.start tail.val = label.1 := Fin.ext (congrArg Fin.val tail.property)
  have included : LocalLiftedInclusion ((A.atlas tail.val).raw sign (rawRemainder label label.1.val))
      ((A.atlas first.val).raw sign label) :=
    (graft_through_prefix A first sign label label.1.val le_rfl).2
  rw [rawRemainder_full] at included
  have atDepth (p : Fin (m + 1)) (h : L.start tail.val = p)
      (sample : AdmittedImplicitGraphSample graph sign p lift x)
      (old : RepresentativeAt (pulledOldRaw L first sign label) (graph.erase lift)
        (ordinaryGraphInput x sample.representative.value)) :
      ∃ r : RepresentativeAt ((A.atlas tail.val).raw sign ⟨p, 0⟩) lift x,
        RawGermOnGraph graph.erase (pulledOldRaw L first sign label)
          ((A.atlas tail.val).raw sign ⟨p, 0⟩) sample.representative r := by
    subst p
    obtain ⟨r, _, germ⟩ := A.admitted tail.val sign lift x sample old
    exact ⟨r, old, germ⟩
  obtain ⟨r, old', germ⟩ := atDepth label.1 start sample old
  obtain ⟨out, _, same⟩ := included.sample r
  exact ⟨out, old', same.symm.trans germ⟩

#print axioms OldSheetAt
#print axioms OldSheetAt.erase
#print axioms LocalSheetInclusion
#print axioms LocalSheetInclusion.of_inclusion
#print axioms RawGermOnGraph.of_sheetInclusion
#print axioms ImplicitTailAtlases.raw_to_selectedOld
#print axioms ImplicitTailAtlases.selectedRaw_at_sample
#print axioms ImplicitTailAtlases.selectedRaw_with_sheet
#print axioms ImplicitTailAtlases.selectedRaw_of_old_sample

end Hilbert16.CleanRoom
