import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestNarrowChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixAnalytic
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
/-! # Matched reference corrections in a finite retest -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

def ScheduledPreparedEndpoint.adjustCoordinates (E : ScheduledPreparedEndpoint source) (offset : ℕ → Space (E.n + E.k))
    (small : Tendsto offset atTop (𝓝 0)) (fixed : ∀ a i, offset a (Fin.natAdd E.n (E.oldFree i)) = 0)
    (room : RegimeAt (E.slots 0).core (fun a => E.anchors.point a + offset a)) : ScheduledPreparedEndpoint source :=
  (E.chain.adjust offset small fixed room).endpoint

namespace ScheduledPreparedRetention

variable {E D : ScheduledPreparedEndpoint source} (p : ScheduledPreparedRetention E D)
  {old : ℕ → Space (E.n + E.k)} {new : ℕ → Space (D.n + D.k)}
  (oldSmall : Tendsto old atTop (𝓝 0)) (newSmall : Tendsto new atTop (𝓝 0))
  (oldFixed : ∀ a i, old a (Fin.natAdd E.n (E.oldFree i)) = 0)
  (newFixed : ∀ a i, new a (Fin.natAdd D.n (D.oldFree i)) = 0)
  (oldRoom : RegimeAt (E.slots 0).core (fun a => E.anchors.point a + old a))
  (newRoom : RegimeAt (D.slots 0).core (fun a => D.anchors.point a + new a))

def adjustCoordinates :
    ScheduledPreparedRetention (E.adjustCoordinates old oldSmall oldFixed oldRoom)
      (D.adjustCoordinates new newSmall newFixed newRoom) where
  node := p.node
  free := p.free
  ordinary := p.ordinary
  slot := p.slot
  zero := p.zero
  base := p.base
  original := p.original
  originalFree := p.originalFree
  freeNode := p.freeNode
  dependent := p.dependent
  coefficients := p.coefficients
  unused := p.unused

/-- The corrected free inputs and the original ones lie in the same
open connected part of the common free domain. This permits small
movements of the inserted free coordinates even when the room in an
original direction is much narrower.
Source: `04-calculus.tex:1121–1135`, `05-elimination.tex:138–155,387–400`. -/
def CorrectionRoom (p : ScheduledPreparedRetention E D) (point : ℕ → Space (D.n + D.k)) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, ∃ V : Set (Space D.k),
    IsOpen V ∧ IsPreconnected V ∧
    D.field.freeInput (D.anchors.point a) ∈ V ∧ D.field.freeInput (point a) ∈ V ∧
    ∀ x, dist (D.field.ordinaryInput x) D.b < r → D.field.freeInput x ∈ V → p.AtPoint x

theorem product_preconnected {n k : ℕ} {U : Set (Space n)} {W : Set (Space k)}
    (ordinary : IsPreconnected U) (free : IsPreconnected W) : IsPreconnected (productSet U W) := by
  let pack := Fin.appendIsometry (α := ℝ) n k
  have image : pack '' (U ×ˢ W) = productSet U W := by
    ext x
    constructor
    · rintro ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩
      change Fin.append t z ∈ productSet U W
      simpa only [productSet, mem_ofPred_eq, Fin.append_left, Fin.append_right] using And.intro ht hz
    · intro hx
      refine ⟨(packetOrdinaryInput x, packetFreeInput x), hx, ?_⟩
      exact Fin.append_castAdd_natAdd
  rw [← image]
  exact (ordinary.prod free).image pack pack.continuous.continuousOn

/-- A pair of corrections with the same retained coordinates
preserves the matched stages when the corrected free coordinates stay
inside the common room. Source: `04-calculus.tex:1121–1135`,
`05-elimination.tex:138–155,254–269,387–400`. -/
theorem sameStage_adjustCoordinates {sub : ℕ → ℕ} {compare : Fin (E.d + 1) → Prop}
    (same : p.SameStage sub compare)
    (shift : ∀ᶠ a in atTop, p.project (new a) = old (sub a))
    (inside : p.CorrectionRoom newRoom.choose.point) :
    (p.adjustCoordinates oldSmall newSmall oldFixed newFixed oldRoom newRoom).SameStage sub compare := by
  obtain ⟨growth, points, clock, _, arrays⟩ := same
  refine ⟨growth, ?_, clock, ?_, arrays⟩
  · filter_upwards [points, shift] with a hp hs
    change p.project (newRoom.choose.point a) = oldRoom.choose.point (sub a)
    rw [newRoom.choose_spec, oldRoom.choose_spec]
    change p.project (D.anchors.point a + new a) = E.anchors.point (sub a) + old (sub a)
    have add (x y : Space (D.n + D.k)) : p.project (x + y) = p.project x + p.project y := by
      funext j
      refine Fin.addCases (fun l => ?_) (fun l => ?_) j <;> simp [ScheduledPreparedRetention.project]
    rw [add, hp, hs]
  · obtain ⟨r, hr, room⟩ := inside
    refine ⟨r, hr, ?_⟩
    filter_upwards [room] with a ha
    obtain ⟨V, openV, _, _, close, common⟩ := ha
    obtain ⟨ε, hε, cover⟩ := Metric.isOpen_iff.mp openV _ close
    refine ⟨ε, hε, fun w ordinary free => ?_⟩
    obtain ⟨target, original, pullback, scale, value⟩ := common w ordinary (cover free)
    exact ⟨target, original, pullback, scale, value⟩

/-- If all current free inputs are unchanged, the matched room is
already a room for the corrected reference. Source: `04-calculus.tex:1121–1135`. -/
theorem correctionRoom_of_fixedFree {sub : ℕ → ℕ} {compare : Fin (E.d + 1) → Prop}
    (same : p.SameStage sub compare)
    (point : ℕ → Space (D.n + D.k))
    (fixed : ∀ a, D.field.freeInput (point a) = D.field.freeInput (D.anchors.point a)) :
    p.CorrectionRoom point := by
  obtain ⟨r, hr, rooms⟩ := same.common
  refine ⟨r, hr, ?_⟩
  filter_upwards [rooms] with a ha
  obtain ⟨ε, positive, common⟩ := ha
  refine ⟨ball (D.field.freeInput (D.anchors.point a)) ε, isOpen_ball,
    (convex_ball _ _).isPreconnected, mem_ball_self positive, ?_, common⟩
  rw [fixed]
  exact mem_ball_self positive

#print axioms product_preconnected
#print axioms sameStage_adjustCoordinates

end ScheduledPreparedRetention

theorem ScheduledPreparedRetention.project_analytic {U V : ScheduledPreparedEndpoint source} (g : ScheduledPreparedRetention U V)
    (x : Space (V.n + V.k)) : AnalyticAt ℝ g.project x := by
  let pos : Fin (U.n + U.k) → Fin (V.n + V.k) :=
    Fin.addCases (fun i => Fin.castAdd V.k (g.ordinary i)) (fun j => Fin.natAdd V.n (g.free j))
  let L : Space (V.n + V.k) →L[ℝ] Space (U.n + U.k) := coordinateSelector pos
  have eq : (L : Space (V.n + V.k) → Space (U.n + U.k)) = g.project := by
    funext y j
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j <;>
      simp only [L, pos, coordinateSelector_apply, ScheduledPreparedRetention.project, Fin.addCases_left,
        Fin.addCases_right, Fin.append_left, Fin.append_right]
  exact eq ▸ L.analyticAt x

private theorem prepared_forall₂_imp_of_positions {X Y : Type*} {p q : X → Y → Prop}
    {xs : List X} {ys : List Y} (pair : List.Forall₂ p xs ys)
    (step : ∀ x ∈ xs, ∀ y ∈ ys, p x y → q x y) : List.Forall₂ q xs ys := by
  induction pair with
  | nil => exact List.Forall₂.nil
  | @cons x y xs ys one rest ih =>
    exact List.Forall₂.cons (step x List.mem_cons_self y List.mem_cons_self one)
      (ih fun a ha b hb => step a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))

namespace ScheduledPreparedRetention

variable {E D : ScheduledPreparedEndpoint source} (p : ScheduledPreparedRetention E D)
  {old : ℕ → Space (E.n + E.k)} {new : ℕ → Space (D.n + D.k)}
  (oldSmall : Tendsto old atTop (𝓝 0)) (newSmall : Tendsto new atTop (𝓝 0))
  (oldFixed : ∀ a i, old a (Fin.natAdd E.n (E.oldFree i)) = 0)
  (newFixed : ∀ a i, new a (Fin.natAdd D.n (D.oldFree i)) = 0)
  (oldRoom : RegimeAt (E.slots 0).core (fun a => E.anchors.point a + old a))
  (newRoom : RegimeAt (D.slots 0).core (fun a => D.anchors.point a + new a))

/-- A matched correction preserves the earlier suffix maps on the
common ordinary and independent free room, including a correction
of a free residual. The analytic identity extends each prefix germ
to the new reference point. Source: `04-calculus.tex:1121–1135`,
`05-elimination.tex:138–155,254–262,387–400`. -/
theorem chronological_adjustCoordinates_of_stage {sub : ℕ → ℕ} {compare : SlotComparison source}
    (same : p.Chronological sub compare) (inside : p.CorrectionRoom newRoom.choose.point)
    (stage : let out := p.adjustCoordinates oldSmall newSmall oldFixed newFixed oldRoom newRoom
      out.SameStage sub (compare _ _ out)) :
    (p.adjustCoordinates oldSmall newSmall oldFixed newFixed oldRoom newRoom).Chronological sub compare := by
  refine ⟨stage, same.2.1, ?_⟩
  let past := fun x : ScheduledPreparedPosition source (E.n + E.k) =>
    (⟨x.before, x.instruction, x.input ∘ id, x.index ∘ id, x.strict.comp strictMono_id⟩ : ScheduledPreparedPosition source (E.n + E.k))
  let future := fun x : ScheduledPreparedPosition source (D.n + D.k) =>
    (⟨x.before, x.instruction, x.input ∘ id, x.index ∘ id, x.strict.comp strictMono_id⟩ : ScheduledPreparedPosition source (D.n + D.k))
  obtain ⟨skip, bound, selected, matchedSteps⟩ := same.2.2
  refine ⟨skip, bound, fun hs => ScheduledPreparedPosition.append_preserves_leading_selection (selected hs), ?_⟩
  change List.Forall₂ _ (E.path.map past ++ [⟨E, .adjust, id, id, strictMono_id⟩])
    ((ScheduledPreparedPosition.append D D.path .adjust id id strictMono_id).drop skip)
  rw [ScheduledPreparedPosition.drop_leading_selection_append bound selected]
  apply List.rel_append
  · apply List.forall₂_map_left_iff.mpr
    apply List.forall₂_map_right_iff.mpr
    apply prepared_forall₂_imp_of_positions matchedSteps
    intro I hI J hJ checked
    obtain ⟨g, seq, stage, insert, step, clock, deep, maps⟩ := checked
    refine ⟨g, seq, stage, insert, step, clock, deep, ?_⟩
    change ∀ᶠ a in atTop, ∀ᶠ x in 𝓝 (newRoom.choose.point a),
      g.project (J.input x) = I.input (p.project x)
    obtain ⟨r, hr, room⟩ := inside
    have oldNear := D.anchors.ordinary_converges.eventually (ball_mem_nhds D.b hr)
    have newNear := newRoom.choose.ordinary_converges.eventually (ball_mem_nhds D.b hr)
    filter_upwards [room, oldNear, newNear, maps] with a shared uncorrected corrected aligned
    obtain ⟨V, openV, connected, base, close, common⟩ := shared
    let U := ball D.b r
    let W := productSet U V
    have openW : IsOpen W := productSet_open U V isOpen_ball openV
    have pre : IsPreconnected W := product_preconnected (convex_ball D.b r).isPreconnected connected
    have original : D.anchors.point a ∈ W := ⟨uncorrected, base⟩
    have adjusted : newRoom.choose.point a ∈ W := ⟨corrected, close⟩
    have admitted (x : Space (D.n + D.k)) (hx : x ∈ W) :
        x ∈ D.field.core.realDomain ∧ p.project x ∈ E.field.core.realDomain :=
      ⟨(common x hx.1 hx.2).target, (common x hx.1 hx.2).original⟩
    have lhs : AnalyticOnNhd ℝ (g.project ∘ J.input) W :=
      fun x hx => (g.project_analytic (J.input x)).comp (D.position_analytic (List.mem_of_mem_drop hJ) x (admitted x hx).1)
    have rhs : AnalyticOnNhd ℝ (I.input ∘ p.project) W :=
      fun x hx => (E.position_analytic hI (p.project x) (admitted x hx).2).comp (p.project_analytic x)
    have everywhere := lhs.eqOn_of_preconnected_of_eventuallyEq rhs pre original aligned
    have near : ∀ᶠ x in 𝓝 (newRoom.choose.point a), x ∈ W := openW.mem_nhds adjusted
    exact near.mono fun _ hx => everywhere hx
  · apply List.Forall₂.cons _ (List.Forall₂.nil)
    refine ⟨p, sub, same.1, ⟨HEq.rfl, HEq.rfl, same.2.1, rfl⟩, ?_, ?_, same.earlier, ?_⟩
    · simp [ScheduledPreparedRetention.step]
    · exact Eventually.of_forall fun _ => rfl
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => rfl

/-- A matched correction retains the full coefficient comparison
on the new exact reference room.
Source: `04-calculus.tex:1121–1135`; `05-elimination.tex:138–155,254–269,387–400`. -/
theorem chronological_adjustCoordinates {sub : ℕ → ℕ} (same : p.Chronological sub)
    (shift : ∀ᶠ a in atTop, p.project (new a) = old (sub a))
    (inside : p.CorrectionRoom newRoom.choose.point) :
    (p.adjustCoordinates oldSmall newSmall oldFixed newFixed oldRoom newRoom).Chronological sub := by
  exact p.chronological_adjustCoordinates_of_stage oldSmall newSmall oldFixed newFixed oldRoom newRoom
    same inside (p.sameStage_adjustCoordinates oldSmall newSmall oldFixed newFixed oldRoom newRoom same.1 shift inside)

/-- With a supplied regime for the corrected refined observations,
the comparison of the two zero coefficients keeps its chronology.
Source: `04-calculus.tex:1121–1135`; `05-elimination.tex:138–155,254–269,387–400`. -/
theorem chronological_adjustCoordinates_zero {sub : ℕ → ℕ}
    (same : p.Chronological sub (fun _ _ g => g.zeroCoefficients))
    (shift : ∀ᶠ a in atTop, p.project (new a) = old (sub a))
    (inside : p.CorrectionRoom newRoom.choose.point) :
    (p.adjustCoordinates oldSmall newSmall oldFixed newFixed oldRoom newRoom).Chronological
      sub (fun _ _ g => g.zeroCoefficients) := by
  exact p.chronological_adjustCoordinates_of_stage oldSmall newSmall oldFixed newFixed oldRoom newRoom
    same inside (p.sameStage_adjustCoordinates oldSmall newSmall oldFixed newFixed oldRoom newRoom same.1 shift inside)

#print axioms chronological_adjustCoordinates_zero

#print axioms chronological_adjustCoordinates

end ScheduledPreparedRetention

end Hilbert16.CleanRoom
