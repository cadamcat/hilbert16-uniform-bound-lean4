import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TailBoundsData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.SourceLossOperations
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.ColumnPoints
import Hilbert16.OwningSymbols.Pending.TailBoundsRestrict
import Hilbert16.OwningSymbols.Pending.TailRequestedMono
import Hilbert16.OwningSymbols.Pending.TailRequestedShape
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.PreparedLoss
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PacketCalculus.TailWindow
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-!
# Subtrees of prepared packets are tails

Source: 04-calculus.tex:101–127,245–313,356–402.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Set Filter Classical
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Prefix predicates on the flag and displayed exponent coordinates. -/
private def flagPrefix (p : Fin m) (π : Space p.val) (ν : Retest.FlagExponent m) : Prop :=
  ∀ (j : Fin m) (hj : j.val < p.val), exponentCoordinates m ν j = π ⟨j.val, hj⟩

private def spacePrefix (p : Fin m) (π : Space p.val) (ν : Space m) : Prop :=
  ∀ (j : Fin m) (hj : j.val < p.val), ν j = π ⟨j.val, hj⟩

private theorem spacePrefix_iff_flagPrefix {p : Fin m} {π : Space p.val} {ν : Space m} :
    flagPrefix p π (exponentOfCoordinates m ν) ↔ spacePrefix p π ν := by
  simp only [flagPrefix, spacePrefix, exponentCoordinates_ofCoordinates]

private theorem spacePrefix_iff_underPrefix_leaf {p : Fin m} {π : Space p.val} {ν : Space m} :
    UnderPrefix p π (PacketLabel.leaf m ν) ↔ spacePrefix p π ν := by
  constructor
  · rintro ⟨h, hα⟩ j hj
    exact hα ⟨j.val, hj⟩
  · intro H
    refine ⟨Nat.le_of_lt p.isLt, fun j => ?_⟩
    exact H ⟨j.val, lt_trans j.isLt p.isLt⟩ j.isLt

private def globalZero (T : Type) (d : ℕ) : LiftedFunction T d where
  Representative := T
  tag := id
  domain := fun _ => Set.univ
  domain_open := fun _ => isOpen_univ
  value := fun _ _ => 0
  smooth := fun _ => contDiffOn_const
  overlap := fun _ _ _ _ _ => rfl

/- Proof sketch (as `backgroundTail_exists`, with the transported bounds of `Q` in place of the
background labels of `C`). Atlas: the raws of `Q` on the labels under `⟨p, π⟩`, globally
defined zero raws elsewhere; tree array restricted to the exponents with prefix `π`.
Formula: `hformula` under the prefix, constants elsewhere. Demand:
`M.prepare (tailRequested p π R)` (`M.refines`, `hguard`; looseness and orders from
`M.controlsSame`; `M.prepare_raiseSideWeight`, `M.prepare_growthExtension`). Evaluation:
`M.evaluateOn` overlaid on the test, restricted label by label (lifts `M.evaluateOn_lift`, terminal lifts
`M.evaluateOn_terminalLift`; the zero raws carry every tag). Growth from `M.growthOfBase`; side need
`M.sideNeed (tailRequested p π R)`; bounds: `hbounds` gives `B'` with
`PreparedBoundsOutput B B'` (safe columns, losses, source and join pullbacks to `B`) and a loss
at most `κ` times the base loss plus `c`, whence the tail losses with factor `κ` and offset
`c`; the label bounds and transitions of `B'` on the requested labels under the prefix are
the tail bounds (`evaluateOverlay_eq_prepared` identifies the evaluations; the transition rate
atom of `Q` is that of `C` by `hlog`). -/
private def restrictedArray (Bg : PacketAtlas Tag F n b) (p : Fin m) (π : Space p.val) :
    PairedArray m n b := fun sign =>
  { coeff := fun ν => if flagPrefix p π ν then (Bg.tree.array sign).coeff ν else 0
    prefixLeftFinite := by
      refine Retest.PrefixLeftFinite.mono (Bg.tree.array sign).prefixLeftFinite ?_
      intro x hx
      simp only [Function.mem_support] at hx ⊢
      intro hzero
      apply hx
      by_cases hc : flagPrefix p π x
      · rw [ite_eq_left hc]; exact hzero
      · rw [ite_eq_right hc] }

/-- The coefficients of the restricted array, with the condition expanded. -/
private theorem restrictedArray_coeff (Bg : PacketAtlas Tag F n b) (p : Fin m)
    (π : Space p.val) (sign : Bool) (ν : Retest.FlagExponent m) :
    (restrictedArray Bg p π sign).coeff ν =
      if ∀ (j : Fin m) (hj : j.val < p.val), exponentCoordinates m ν j = π ⟨j.val, hj⟩ then
        (Bg.tree.array sign).coeff ν
      else 0 := by
  by_cases h : flagPrefix p π ν
  · have h' : ∀ (j : Fin m) (hj : j.val < p.val),
        exponentCoordinates m ν j = π ⟨j.val, hj⟩ := h
    rw [show (restrictedArray Bg p π sign).coeff ν = (Bg.tree.array sign).coeff ν from by
      simp only [restrictedArray, ite_eq_left h]]
    rw [ite_eq_left h']
  · have h' : ¬ ∀ (j : Fin m) (hj : j.val < p.val),
        exponentCoordinates m ν j = π ⟨j.val, hj⟩ := h
    rw [show (restrictedArray Bg p π sign).coeff ν = 0 from by
      simp only [restrictedArray, ite_eq_right h]]
    rw [ite_eq_right h']

/-- The packet tree with its array restricted by the prefix condition. -/
private def restrictedTree (Bg : PacketAtlas Tag F n b) (p : Fin m) (π : Space p.val) :
    PacketTree m n b where
  children := Bg.tree.children
  children_left_finite := Bg.tree.children_left_finite
  array := restrictedArray Bg p π
  absent_leaf := by
    intro sign ν j h
    rw [restrictedArray_coeff]
    by_cases hc : ∀ (j' : Fin m) (hj : j'.val < p.val),
        exponentCoordinates m (exponentOfCoordinates m ν) j' = π ⟨j'.val, hj⟩
    · rw [ite_eq_left hc]
      exact Bg.tree.absent_leaf sign ν j h
    · rw [ite_eq_right hc]

/-- The raw under the prefix, the zero function elsewhere. -/
private def restrictedRaw (Bg : PacketAtlas Tag F n b) (p : Fin m) (π : Space p.val)
    (sign : Bool) (α : PacketLabel m) : LiftedFunction Tag (n + k) :=
  if UnderPrefix p π α then Bg.raw sign α else globalZero Tag (n + k)

private theorem restrictedRaw_of_under {Bg : PacketAtlas Tag F n b} {p : Fin m}
    {π : Space p.val} {sign : Bool} {α : PacketLabel m} (h : UnderPrefix p π α) :
    restrictedRaw Bg p π sign α = Bg.raw sign α := by
  simp only [restrictedRaw, ite_eq_left h]

private theorem restrictedRaw_of_not_under {Bg : PacketAtlas Tag F n b} {p : Fin m}
    {π : Space p.val} {sign : Bool} {α : PacketLabel m} (h : ¬ UnderPrefix p π α) :
    restrictedRaw Bg p π sign α = globalZero Tag (n + k) := by
  simp only [restrictedRaw, ite_eq_right h]

/-- The central at the root band, the zero function otherwise. -/
private def restrictedCentral (Bg : PacketAtlas Tag F n b) (p : Fin m) :
    LiftedFunction Tag (n + k) :=
  if p.val = 0 then Bg.central else globalZero Tag (n + k)

private theorem restrictedCentral_of_zero {Bg : PacketAtlas Tag F n b} {p : Fin m}
    (h : p.val = 0) : restrictedCentral Bg p = Bg.central := by
  simp only [restrictedCentral, ite_eq_left h]

private theorem restrictedCentral_of_ne_zero {Bg : PacketAtlas Tag F n b} {p : Fin m}
    (h : p.val ≠ 0) : restrictedCentral Bg p = globalZero Tag (n + k) := by
  simp only [restrictedCentral, ite_eq_right h]

/-- The coefficient of a restricted exponent: the packet coefficient under
the prefix, the zero coefficient elsewhere. -/
private def restrictedCoefficient (Bg : PacketAtlas Tag F n b) (p : Fin m) (π : Space p.val)
    (sign : Bool) (ν : Space m) :
    OrdinaryCoefficient n b ((restrictedArray Bg p π sign).coeff (exponentOfCoordinates m ν)) := by
  by_cases h : flagPrefix p π (exponentOfCoordinates m ν)
  · refine
      { domain := (Bg.coefficient sign ν).domain
        domain_open := (Bg.coefficient sign ν).domain_open
        contains_germ := (Bg.coefficient sign ν).contains_germ
        value := (Bg.coefficient sign ν).value
        analytic := (Bg.coefficient sign ν).analytic
        coefficient_germ := ?_ }
    rw [show (restrictedArray Bg p π sign).coeff (exponentOfCoordinates m ν) =
        (Bg.tree.array sign).coeff (exponentOfCoordinates m ν) from by
      rw [restrictedArray_coeff]
      rw [ite_eq_left (show ∀ (j : Fin m) (hj : j.val < p.val),
          exponentCoordinates m (exponentOfCoordinates m ν) j = π ⟨j.val, hj⟩ from h)]]
    exact (Bg.coefficient sign ν).coefficient_germ
  · have hz : (restrictedArray Bg p π sign).coeff (exponentOfCoordinates m ν) = 0 := by
      rw [restrictedArray_coeff]
      rw [ite_eq_right (show ¬ ∀ (j : Fin m) (hj : j.val < p.val),
          exponentCoordinates m (exponentOfCoordinates m ν) j = π ⟨j.val, hj⟩ from h)]
    refine
      { domain := Set.univ
        domain_open := isOpen_univ
        contains_germ := Set.mem_univ _
        value := fun _ => 0
        analytic := analyticOnNhd_const
        coefficient_germ := ?_ }
    rw [hz]
    rfl

private theorem restrictedCoefficient_value_of_flagPrefix {Bg : PacketAtlas Tag F n b}
    {p : Fin m} {π : Space p.val} {sign : Bool} {ν : Space m}
    (h : flagPrefix p π (exponentOfCoordinates m ν)) :
    (restrictedCoefficient Bg p π sign ν).value = (Bg.coefficient sign ν).value := by
  simp only [restrictedCoefficient, dite_eq_left h]

private theorem restrictedCoefficient_value_of_not_flagPrefix {Bg : PacketAtlas Tag F n b}
    {p : Fin m} {π : Space p.val} {sign : Bool} {ν : Space m}
    (h : ¬ flagPrefix p π (exponentOfCoordinates m ν)) :
    (restrictedCoefficient Bg p π sign ν).value = fun _ => 0 := by
  simp only [restrictedCoefficient, dite_eq_right h]

private theorem restrictedCoefficient_domain_of_flagPrefix {Bg : PacketAtlas Tag F n b}
    {p : Fin m} {π : Space p.val} {sign : Bool} {ν : Space m}
    (h : flagPrefix p π (exponentOfCoordinates m ν)) :
    (restrictedCoefficient Bg p π sign ν).domain = (Bg.coefficient sign ν).domain := by
  simp only [restrictedCoefficient, dite_eq_left h]

private theorem restrictedCoefficient_domain_of_not_flagPrefix {Bg : PacketAtlas Tag F n b}
    {p : Fin m} {π : Space p.val} {sign : Bool} {ν : Space m}
    (h : ¬ flagPrefix p π (exponentOfCoordinates m ν)) :
    (restrictedCoefficient Bg p π sign ν).domain = Set.univ := by
  simp only [restrictedCoefficient, dite_eq_right h]

/-- The root label is under the prefix of a band of index zero. -/
private theorem underPrefix_root_of_zero {p : Fin m} {π : Space p.val} (h : p.val = 0) :
    UnderPrefix p π (PacketLabel.root m) := by
  refine ⟨by simp [PacketLabel.root, h], fun j => ?_⟩
  exact absurd j.isLt (by simp [h])

/-- A band of nonzero index has no root under its prefix. -/
private theorem not_underPrefix_root_of_ne_zero {p : Fin m} {π : Space p.val}
    (h : p.val ≠ 0) : ¬ UnderPrefix p π (PacketLabel.root m) := by
  intro hu
  obtain ⟨hle, _⟩ := hu
  exact h (Nat.le_zero.mp (by simpa [PacketLabel.root] using hle))

/-- The restricted atlas of `Q` under `(p, π)`. -/
private def restrictedPacketAtlas (Q : PacketCore Tag F n b) (p : Fin m) (π : Space p.val) :
    PacketAtlas Tag F n b where
  tree := restrictedTree Q.toPacketAtlas p π
  raw := restrictedRaw Q.toPacketAtlas p π
  raw_independent := by
    intro sign α
    by_cases h : UnderPrefix p π α
    · rw [restrictedRaw_of_under h]
      exact Q.toPacketAtlas.raw_independent sign α
    · rw [restrictedRaw_of_not_under h]
      exact fun _ _ _ _ _ _ _ => rfl
  central := restrictedCentral Q.toPacketAtlas p
  central_holomorphic := by
    by_cases h : p.val = 0
    · rw [restrictedCentral_of_zero h]
      exact fun r => Q.toPacketAtlas.central_holomorphic r
    · rw [restrictedCentral_of_ne_zero h]
      exact fun _ => analyticOnNhd_const
  root_coverage := by
    intro sign
    by_cases h : p.val = 0
    · rw [restrictedRaw_of_under (Bg := Q.toPacketAtlas) (underPrefix_root_of_zero h),
        restrictedCentral_of_zero h]
      intro r x hx
      exact Q.toPacketAtlas.root_coverage sign r x hx
    · rw [restrictedRaw_of_not_under (Bg := Q.toPacketAtlas)
          (not_underPrefix_root_of_ne_zero h),
        restrictedCentral_of_ne_zero h]
      intro r x _
      exact ⟨⟨r, Set.mem_univ x, rfl⟩⟩
  root_identity := by
    intro sign
    by_cases h : p.val = 0
    · rw [restrictedRaw_of_under (Bg := Q.toPacketAtlas) (underPrefix_root_of_zero h),
        restrictedCentral_of_zero h]
      intro lift x r s
      exact Q.toPacketAtlas.root_identity sign lift x r s
    · rw [restrictedRaw_of_not_under (Bg := Q.toPacketAtlas)
          (not_underPrefix_root_of_ne_zero h),
        restrictedCentral_of_ne_zero h]
      intro _ _ _ _
      rfl
  coefficient := restrictedCoefficient Q.toPacketAtlas p π
  terminal_identity := by
    intro sign ν
    by_cases h : UnderPrefix p π (PacketLabel.leaf m ν)
    · have hf : flagPrefix p π (exponentOfCoordinates m ν) :=
        spacePrefix_iff_flagPrefix.mpr (spacePrefix_iff_underPrefix_leaf.mp h)
      rw [restrictedRaw_of_under (Bg := Q.toPacketAtlas) h,
        restrictedCoefficient_value_of_flagPrefix (Bg := Q.toPacketAtlas) hf,
        restrictedCoefficient_domain_of_flagPrefix (Bg := Q.toPacketAtlas) hf]
      intro r x hx hx'
      exact Q.toPacketAtlas.terminal_identity sign ν r x hx hx'
    · have hf : ¬ flagPrefix p π (exponentOfCoordinates m ν) := fun hf =>
        h (spacePrefix_iff_underPrefix_leaf.mpr (spacePrefix_iff_flagPrefix.mp hf))
      rw [restrictedRaw_of_not_under (Bg := Q.toPacketAtlas) h,
        restrictedCoefficient_value_of_not_flagPrefix (Bg := Q.toPacketAtlas) hf,
        restrictedCoefficient_domain_of_not_flagPrefix (Bg := Q.toPacketAtlas) hf]
      intro _ _ _ _
      rfl
  absent_raw := by
    intro sign j α a ha
    by_cases h : UnderPrefix p π (PacketLabel.child j α a)
    · rw [restrictedRaw_of_under (Bg := Q.toPacketAtlas) h]
      intro r x hx
      exact Q.toPacketAtlas.absent_raw sign j α a ha r x hx
    · rw [restrictedRaw_of_not_under (Bg := Q.toPacketAtlas) h]
      intro _ _ _
      rfl

/-- Transport a local packet formula along an identity of lifted functions. -/
private theorem localPacketFormula_congr {C : PacketCore Tag F n b}
    {g g' : LiftedFunction Tag (n + k)} (h : g = g') {f : PacketFormula C}
    (hf : LocalPacketFormula C g' f) : LocalPacketFormula C g f := by
  cases h
  exact hf

/-- A lifted function with zero values is locally given by the zero formula. -/
private theorem constant_zero_localPacketFormula (C : PacketCore Tag F n b)
    (g : LiftedFunction Tag (n + k)) (hzero : ∀ r x, g.value r x = 0) :
    LocalPacketFormula C g (.constant 0) := by
  refine ⟨fun r x hx => ?_⟩
  refine ⟨g.domain r, fun _ _ => 0, g.domain_open r, hx, fun _ hy => hy, ?_, ?_, ?_⟩
  · intro a ha
    simp only [PacketFormula.atoms, List.not_mem_nil] at ha
  · intro _ _
    trivial
  · intro y _
    exact hzero r y

/-- Every raw of `restrictedPacketAtlas Q p π` is a local packet formula in `C`. -/
private theorem restrictedPacketAtlas_formula (C : PacketCore Tag F n b)
    {Q : PacketCore Tag F n b} (p : Fin m) (π : Space p.val)
    (hformula : ∀ sign α, UnderPrefix p π α → α.1.val ≠ m →
      ∃ f : PacketFormula C, LocalPacketFormula C (Q.raw sign α) f) :
    ∀ sign α, α.1.val ≠ m → ∃ f : PacketFormula C,
      LocalPacketFormula C ((restrictedPacketAtlas Q p π).raw sign α) f := by
  intro sign α hterminal
  by_cases h : UnderPrefix p π α
  · obtain ⟨f, hf⟩ := hformula sign α h hterminal
    exact ⟨f, localPacketFormula_congr (restrictedRaw_of_under (Bg := Q.toPacketAtlas) h) hf⟩
  · refine ⟨.constant 0, ?_⟩
    rw [show (restrictedPacketAtlas Q p π).raw sign α = globalZero Tag (n + k) from
      restrictedRaw_of_not_under (Bg := Q.toPacketAtlas) h]
    exact constant_zero_localPacketFormula C _ (fun _ _ => rfl)

private theorem tailRequested_zeroPrefix {p : Fin m} {π : Space p.val}
    {R : PacketRequest m n k b} (h : ZeroPrefixTailRequest p π R) :
    ZeroPrefixTailRequest p π (tailRequested p π R) := by
  refine ⟨?_, h.2⟩
  intro sign α hmem
  simp only [tailRequested, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq] at hmem
  rcases hmem with hmem | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact h.1 sign α hmem
  · exact le_rfl
  · exact le_rfl

private theorem tailRequested_growthExtension {p : Fin m} {π : Space p.val}
    {L R : PacketRequest m n k b} (h : L.GrowthExtension R) :
    (tailRequested p π L).GrowthExtension (tailRequested p π R) := by
  rcases h.refines with
    ⟨hlab, hjoin, hder, huse, hside, heps, htr, hnorm, hjet, htay, hback, hsm, hlg⟩
  exact {
    refines := ⟨Finset.union_subset_union hlab subset_rfl, hjoin, hder, huse, hside, heps, htr,
      hnorm, hjet, htay, hback, hsm, hlg⟩
    retainedJoins := h.retainedJoins
    derivatives := h.derivatives
    maximumJoinEpsilon := h.maximumJoinEpsilon
    normalizations := h.normalizations
    jetOrder := h.jetOrder
    taylorOrder := h.taylorOrder
    backstep := h.backstep
    angularBufferPowers := h.angularBufferPowers
    safeIntervalLength := h.safeIntervalLength
    collarWindowConstant := h.collarWindowConstant }

private theorem complexIndependentJet_zero {d : ℕ}
    (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word (fun _ : ComplexSpace d => (0 : ℂ)) = fun _ => 0 := by
  induction word with
  | nil => rfl
  | cons _slot rest ih =>
    funext x
    change fderiv ℝ (complexIndependentJet rest (fun _ : ComplexSpace d => (0 : ℂ))) x _ = 0
    rw [ih]
    change fderiv ℝ (fun _ : ComplexSpace d => (0 : ℂ)) x _ = 0
    rw [fderiv_const_apply]
    rfl

private def transportLifted {d : ℕ} {g g' : LiftedFunction Tag d} {D D' : Set ℂ}
    {input : ℂ → ComplexSpace d} (hg : g' = g) (hD : D' = D)
    (ev : LiftedEvaluation g D input) : LiftedEvaluation g' D' input where
  lift := ev.lift
  jet := ev.jet
  locally_represented := by
    subst hg
    subst hD
    exact ev.locally_represented

private def zeroLiftedEvaluation {d : ℕ} (g : LiftedFunction Tag d)
    (input : ℂ → ComplexSpace d) (hzero : ∀ r x, g.value r x = 0)
    (hcover : ∀ t : Tag, ∃ r : g.Representative, g.tag r = t ∧ g.domain r = Set.univ)
    (t : Tag) : LiftedEvaluation g Set.univ input where
  lift := t
  jet := fun _ _ => 0
  locally_represented := by
    intro z _
    rcases hcover t with ⟨r, htag, hdom⟩
    refine ⟨Set.univ, r, isOpen_univ, Set.mem_univ z, htag, ?_⟩
    intro w _
    refine ⟨?_, ?_⟩
    · rw [hdom]
      exact Set.mem_univ (input w)
    · intro word
      rw [show g.value r = fun _ => (0 : ℂ) from funext fun x => hzero r x]
      exact (congrFun (complexIndependentJet_zero word) (input w)).symm

private def preparedTailTag {C : PacketCore Tag F n b} {W : PacketRequest m n k b}
    {T : PacketTest F n b W} (E : PacketEvaluation C T) (p : Fin m) (sign : Bool)
    (α : PacketLabel m) : Tag :=
  if h : α.1.val < m then E.lift sign ⟨α.1.val, h⟩ else E.terminalLift sign

private def preparedTailDomain {Q : PacketCore Tag F n b} {W' : PacketRequest m n k b}
    {T' : PacketTest F n b W'} (E' : PacketEvaluation Q T') (p : Fin m) (π : Space p.val)
    (sign : Bool) (α : PacketLabel m) : Set ℂ :=
  if UnderPrefix p π α then E'.domain sign α else Set.univ

/-- An overlay keeps the backstep of the base request, so weakening to it keeps every room. -/
private theorem overlay_room {S W : PacketRequest m n k b} (T : PacketTest F n b W)
    (h : (S.overlay W).Refines W) (sign : Bool) (j : Fin m) :
    (T.weaken h).geometry.room sign j = T.geometry.room sign j :=
  T.weaken_room_of_backstep h rfl sign j

/-- The overlay carries the original angular room at every occurrence
because its backstep is unchanged.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109. -/
private theorem overlay_owner {S W : PacketRequest m n k b}
    (T : PacketTest F n b W) (hSW : S.Refines W) (sign : Bool) (j : Fin m) (r : PacketRegion) :
    T.ownerRegion sign j r ⊆
      (T.weaken (PacketRequest.overlay_refines_right hSW)).ownerRegion sign j r := by
  cases r <;> simp only [PacketTest.ownerRegion, overlay_room] <;> exact Set.Subset.rfl

private theorem overlay_family_room {S W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (h : (S.overlay W).Refines W) (i : ι) (sign : Bool)
    (j : Fin m) :
    ((A.weaken h rfl).test i).geometry.room sign j = (A.test i).geometry.room sign j :=
  (A.test i).weaken_room_of_backstep h rfl sign j

private theorem preparedOverlay_terminalLift {C Q : PacketCore Tag F n b}
    (M : PreparedPacketEvaluationMap C Q) {S W : PacketRequest m n k b}
    (hW : (M.prepare S).Refines W) {T : PacketTest F n b W}
    (E : PacketEvaluation C T) :
    (M.evaluateOverlay hW E).terminalLift = E.terminalLift := by
  exact M.evaluateOn_terminalLift S W hW T E

private theorem preparedTailDomain_prefix {Q : PacketCore Tag F n b}
    {W' : PacketRequest m n k b} {T' : PacketTest F n b W'} (E' : PacketEvaluation Q T')
    (p : Fin m) (π : Space p.val) (sign : Bool) (α : PacketLabel m)
    (h : UnderPrefix p π α) :
    preparedTailDomain E' p π sign α = E'.domain sign α := by
  unfold preparedTailDomain
  rw [ite_eq_left h]

private theorem preparedTailDomain_outside {Q : PacketCore Tag F n b}
    {W' : PacketRequest m n k b} {T' : PacketTest F n b W'} (E' : PacketEvaluation Q T')
    (p : Fin m) (π : Space p.val) (sign : Bool) (α : PacketLabel m)
    (h : ¬ UnderPrefix p π α) :
    preparedTailDomain E' p π sign α = Set.univ := by
  unfold preparedTailDomain
  rw [ite_eq_right h]

private def preparedTailRaw {C Q : PacketCore Tag F n b}
    (M : PreparedPacketEvaluationMap C Q) (p : Fin m) (π : Space p.val)
    {S W : PacketRequest m n k b} (hW : (M.prepare S).Refines W)
    {T : PacketTest F n b W} (E : PacketEvaluation C T)
    (sign : Bool) (α : PacketLabel m) :
    LiftedEvaluation ((restrictedPacketAtlas Q p π).raw sign α)
      (preparedTailDomain (M.evaluateOverlay hW E) p π sign α) T.input :=
  if h : UnderPrefix p π α then
    transportLifted (restrictedRaw_of_under (Bg := Q.toPacketAtlas) h)
      (preparedTailDomain_prefix (M.evaluateOverlay hW E) p π sign α h)
      ((M.evaluateOverlay hW E).raw sign α)
  else
    transportLifted (restrictedRaw_of_not_under (Bg := Q.toPacketAtlas) h)
      (preparedTailDomain_outside (M.evaluateOverlay hW E) p π sign α h)
      (zeroLiftedEvaluation (globalZero Tag (n + k)) T.input
        (fun _ _ => rfl) (fun t => ⟨t, rfl, rfl⟩)
        (preparedTailTag E p sign α))

private theorem preparedTailRaw_lift_prefix {C Q : PacketCore Tag F n b}
    (M : PreparedPacketEvaluationMap C Q) (p : Fin m) (π : Space p.val)
    {S W : PacketRequest m n k b} (hW : (M.prepare S).Refines W)
    {T : PacketTest F n b W} (E : PacketEvaluation C T)
    (sign : Bool) (j : Fin m) (α : Space j.val)
    (h : UnderPrefix p π ⟨j.castSucc, α⟩) :
    (preparedTailRaw M p π hW E sign ⟨j.castSucc, α⟩).lift = E.lift sign j := by
  unfold preparedTailRaw
  rw [dite_eq_left h]
  change ((M.evaluateOverlay hW E).raw sign ⟨j.castSucc, α⟩).lift = E.lift sign j
  rw [(M.evaluateOverlay hW E).raw_lift sign j α, M.evaluateOverlay_lift hW E]

private theorem preparedTailRaw_lift_outside {C Q : PacketCore Tag F n b}
    (M : PreparedPacketEvaluationMap C Q) (p : Fin m) (π : Space p.val)
    {S W : PacketRequest m n k b} (hW : (M.prepare S).Refines W)
    {T : PacketTest F n b W} (E : PacketEvaluation C T)
    (sign : Bool) (j : Fin m) (α : Space j.val)
    (h : ¬ UnderPrefix p π ⟨j.castSucc, α⟩) :
    (preparedTailRaw M p π hW E sign ⟨j.castSucc, α⟩).lift = E.lift sign j := by
  unfold preparedTailRaw
  rw [dite_eq_right h]
  unfold preparedTailTag
  have hlt : (⟨j.castSucc, α⟩ : PacketLabel m).1.val < m := j.isLt
  rw [dite_eq_left hlt]
  exact congr_arg (E.lift sign) (Fin.ext rfl)

private theorem preparedTailRaw_jet_prefix {C Q : PacketCore Tag F n b}
    (M : PreparedPacketEvaluationMap C Q) (p : Fin m) (π : Space p.val)
    {S W : PacketRequest m n k b} (hW : (M.prepare S).Refines W)
    {T : PacketTest F n b W} (E : PacketEvaluation C T)
    (sign : Bool) (α : PacketLabel m) (h : UnderPrefix p π α) :
    (preparedTailRaw M p π hW E sign α).jet = ((M.evaluateOverlay hW E).raw sign α).jet := by
  unfold preparedTailRaw
  rw [dite_eq_left h]
  rfl

private theorem preparedTailRaw_jet_outside {C Q : PacketCore Tag F n b}
    (M : PreparedPacketEvaluationMap C Q) (p : Fin m) (π : Space p.val)
    {S W : PacketRequest m n k b} (hW : (M.prepare S).Refines W)
    {T : PacketTest F n b W} (E : PacketEvaluation C T)
    (sign : Bool) (α : PacketLabel m) (h : ¬ UnderPrefix p π α) :
    (preparedTailRaw M p π hW E sign α).jet = fun _ _ => 0 := by
  unfold preparedTailRaw
  rw [dite_eq_right h]
  rfl

/-- The selected subtree starts no earlier than the prepared packet.
Source: 03-separation.tex:91–112,1380–1392 and 04-calculus.tex:46–77. -/
private theorem subtree_start {C Q : PacketCore Tag F n b}
    (M : PreparedPacketEvaluationMap C Q) {S W : PacketRequest m n k b}
    (hW : (M.prepare S).Refines W) (u : ℝ) :
    u - W.backstep ≤ u - S.backstep :=
  sub_le_sub_left ((M.refines S).trans hW).2.2.2.2.2.2.2.2.2.2.1 u

/-- The selected tail only shortens the backward segment. The overlay
has the original cut and hence contains every retained occurrence.
Source: 03-separation.tex:91–147,1380–1392 and 04-calculus.tex:46–77,95–109. -/
private theorem subtree_owner {S W : PacketRequest m n k b}
    (T : PacketTest F n b W) (h : T.TailRoom S) (hSW : S.Refines W)
    (sign : Bool) (j : Fin m) (r : PacketRegion) :
    (T.onTail S h).ownerRegion sign j r ⊆
      (T.weaken (PacketRequest.overlay_refines_right hSW)).ownerRegion sign j r := by
  refine (T.ownerRegion_onTail_subset h sign j r).trans ?_
  cases r <;> simp only [PacketTest.ownerRegion, overlay_room] <;> exact Set.Subset.rfl

private def preparedSubtreeEval {C Q : PacketCore Tag F n b}
    (M : PreparedPacketEvaluationMap C Q) (p : Fin m) (π : Space p.val)
    {S W : PacketRequest m n k b} (hW : (M.prepare S).Refines W)
    {T : PacketTest F n b W} (E : PacketEvaluation C T) :
    TailEvalOn S (restrictedPacketAtlas Q p π) E where
  room := T.tailRoom_of_backstep ((M.refines S).trans hW).2.2.2.2.2.2.2.2.2.2.1
  coverageThreshold := (M.evaluateOverlay hW E).coverageThreshold
  coverage_ready := (M.evaluateOverlay hW E).coverage_ready
  domain := preparedTailDomain (M.evaluateOverlay hW E) p π
  domain_open := fun sign α => by
    unfold preparedTailDomain
    split_ifs
    · exact (M.evaluateOverlay hW E).domain_open sign α
    · exact isOpen_univ
  raw := preparedTailRaw M p π hW E
  lift := fun sign j α => by
    by_cases h : UnderPrefix p π ⟨j.castSucc, α⟩
    · exact preparedTailRaw_lift_prefix M p π hW E sign j α h
    · exact preparedTailRaw_lift_outside M p π hW E sign j α h
  terminal_lift := by
    intro sign ν
    by_cases h : UnderPrefix p π (PacketLabel.leaf m ν)
    · unfold preparedTailRaw
      rw [dite_eq_left h]
      calc
        _ = ((M.evaluateOverlay hW E).raw sign (PacketLabel.leaf m ν)).lift := rfl
        _ = (M.evaluateOverlay hW E).terminalLift sign :=
          (M.evaluateOverlay hW E).raw_terminal_lift sign ν
        _ = E.terminalLift sign := congrFun (preparedOverlay_terminalLift M hW E) sign
    · unfold preparedTailRaw
      rw [dite_eq_right h]
      change preparedTailTag E p sign (PacketLabel.leaf m ν) = E.terminalLift sign
      simp [preparedTailTag, PacketLabel.leaf]
  requested := fun sign j α hmem => by
    by_cases h : UnderPrefix p π ⟨j.castSucc, α⟩
    · rw [preparedTailDomain_prefix (M.evaluateOverlay hW E) p π sign ⟨j.castSucc, α⟩ h]
      exact fun _ hz => (M.evaluateOverlay hW E).requested_band sign j α hmem
        ⟨subtree_owner T (T.tailRoom_of_backstep ((M.refines S).trans hW).2.2.2.2.2.2.2.2.2.2.1)
          ((M.refines S).trans hW) sign j .band hz.1,
           (subtree_start M hW _).trans hz.2.1, hz.2.2⟩
    · rw [preparedTailDomain_outside (M.evaluateOverlay hW E) p π sign ⟨j.castSucc, α⟩ h]
      exact Set.subset_univ _
  domain_uses := fun u hu hnone hguard => by
    by_cases h : UnderPrefix p π u.label
    · rw [preparedTailDomain_prefix (M.evaluateOverlay hW E) p π u.sign u.label h]
      have hdom := (M.evaluateOverlay hW E).requested_domains u hu
      simp only [hnone] at hdom
      exact fun _ hz => hdom hguard
        ⟨subtree_owner T (T.tailRoom_of_backstep ((M.refines S).trans hW).2.2.2.2.2.2.2.2.2.2.1)
          ((M.refines S).trans hW) u.sign u.owner u.region hz.1,
          (subtree_start M hW _).trans hz.2.1, hz.2.2⟩
    · rw [preparedTailDomain_outside (M.evaluateOverlay hW E) p π u.sign u.label h]
      exact Set.subset_univ _

private theorem scale_re_positive {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) {sign : Bool} {j i : Fin m} {z : ℂ}
    (hji : j ≤ i) (hz : z ∈ (G.room sign j).domain) :
    0 < ((G.determination sign j).scale i z).re := by
  have href := G.reference_positive sign j i z.re hz.1
  have hpositive : 0 < P.scale i z.re / (1 + P.referenceLog i z.re) ^ G.bufferPower :=
    div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
  exact hpositive.trans_le (G.retained_buffer sign j i z hji hz)

private theorem exceptional_nonnegative {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (i : Fin m) : 0 ≤ P.exceptional i := by
  cases h : P.uncappedAnchor i with
  | none => simp only [FreePath.exceptional, h]; norm_num
  | some x =>
    simp only [FreePath.exceptional, h]
    change 0 ≤ Real.log (2 + x)
    apply Real.log_nonneg
    have hx := P.uncapped_positive i x h
    linarith

private theorem enteringExceptional_nonnegative {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (j : Fin m) : 0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split_ifs with h
  · exact exceptional_nonnegative _ _
  · exact le_rfl

private theorem logPlusNorm_zero : logPlusNorm (0 : ℂ) = 0 := by
  simp [logPlusNorm]

private theorem preparedSubtree_growthOfBase {C Q : PacketCore Tag F n b}
    (M : PreparedPacketEvaluationMap C Q) (p : Fin m) (π : Space p.val)
    {R L W : PacketRequest m n k b}
    (hW : (M.prepare (tailRequested p π R)).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ a, PacketEvaluation C (A.test a)) (K : ℝ)
    (hLR : L.GrowthExtension R)
    (hK : PacketLabelGrowth A E (M.prepare (tailRequested p π L)) K) :
    TailLabelGrowth L (tailRequested p π R) (restrictedPacketAtlas Q p π) A
      (fun a => preparedSubtreeEval M p π hW (E a))
      |M.growthTransport (tailRequested p π L) K| := by
  have hLR' := tailRequested_growthExtension (p := p) (π := π) hLR
  obtain ⟨H, hH, g⟩ := M.growthOfBase ι (tailRequested p π R) W hW A E
    (tailRequested p π L) K hLR' hK
  let K' := M.growthTransport (tailRequested p π L) K
  refine ⟨H, hH, ?_, ?_⟩
  · intro i sign j α word hword z hz
    have hzdom : z ∈ ((A.test i).geometry.room sign j).domain :=
      ((A.test i).ownerRegion_onTail_subset (preparedSubtreeEval M p π hW (E i)).room sign j .band hz.1.1).1
    have hscale := (scale_re_positive (A.test i).geometry le_rfl hzdom).le
    have hexc := enteringExceptional_nonnegative (A.test i).path j
    by_cases hpre : UnderPrefix p π ⟨j.castSucc, α⟩
    · have hjet : ((preparedSubtreeEval M p π hW (E i)).raw sign ⟨j.castSucc, α⟩).jet =
          ((M.evaluateOverlay hW (E i)).raw sign ⟨j.castSucc, α⟩).jet :=
        preparedTailRaw_jet_prefix M p π hW (E i) sign ⟨j.castSucc, α⟩ hpre
      rw [hjet]

      have sub := subtree_owner (A.test i) (preparedSubtreeEval M p π hW (E i)).room
        ((M.refines (tailRequested p π R)).trans hW)
      have hg := g.raw_growth i sign j α word hword z
        ⟨⟨sub sign j .band hz.1.1, (subtree_start M hW _).trans hz.1.2.1, hz.1.2.2⟩,
          tail_demand_inclusion (tailRequested_refines p π L).1
            (fun _ h => h) (PacketTest.mainDemandAt_mono sub hz.2)⟩
      exact hg.trans (add_le_add
        (mul_le_mul_of_nonneg_right (le_abs_self K') hscale)
        (mul_le_mul_of_nonneg_right (le_abs_self K') hexc))
    · have hjet : ((preparedSubtreeEval M p π hW (E i)).raw sign ⟨j.castSucc, α⟩).jet =
          fun _ _ => 0 :=
        preparedTailRaw_jet_outside M p π hW (E i) sign ⟨j.castSucc, α⟩ hpre
      rw [hjet, logPlusNorm_zero]
      exact add_nonneg (mul_nonneg (abs_nonneg K') hscale) (mul_nonneg (abs_nonneg K') hexc)
  · intro i sign j α word hword z hz used
    have hzdom : z ∈ ((A.test i).geometry.room sign j).domain :=
      ((A.test i).ownerRegion_onTail_subset (preparedSubtreeEval M p π hW (E i)).room sign j .fringe hz.1).1
    have hscale := (scale_re_positive (A.test i).geometry le_rfl hzdom).le
    by_cases hpre : UnderPrefix p π ⟨j.castSucc, α⟩
    · have hjet : ((preparedSubtreeEval M p π hW (E i)).raw sign ⟨j.castSucc, α⟩).jet =
          ((M.evaluateOverlay hW (E i)).raw sign ⟨j.castSucc, α⟩).jet :=
        preparedTailRaw_jet_prefix M p π hW (E i) sign ⟨j.castSucc, α⟩ hpre
      rw [hjet]

      have sub := subtree_owner (A.test i) (preparedSubtreeEval M p π hW (E i)).room
        ((M.refines (tailRequested p π R)).trans hW)
      have hg := g.side_growth i sign j α word hword z
        ⟨sub sign j .fringe hz.1, (subtree_start M hW _).trans hz.2.1, hz.2.2⟩
        (tail_demand_inclusion (tailRequested_refines p π L).1
          (fun _ h => h) (PacketTest.mainDemandAt_mono (overlay_owner (A.test i) ((M.refines (tailRequested p π R)).trans hW)) used))
      exact hg.trans (mul_le_mul_of_nonneg_right (le_abs_self K') hscale)
    · have hjet : ((preparedSubtreeEval M p π hW (E i)).raw sign ⟨j.castSucc, α⟩).jet =
          fun _ _ => 0 :=
        preparedTailRaw_jet_outside M p π hW (E i) sign ⟨j.castSucc, α⟩ hpre
      rw [hjet, logPlusNorm_zero]
      exact mul_nonneg (abs_nonneg K') hscale

private theorem liftedDefect_eq_of_jet_eq {d : ℕ} {g g' : LiftedFunction Tag d}
    {D D' : Set ℂ} {input : ℂ → ComplexSpace d}
    (V : LiftedEvaluation g D input) (V' : LiftedEvaluation g' D' input)
    (hjet : V.jet = V'.jet) (word : List (ComplexDerivativeSlot d))
    (direction : DefectDirection d) :
    liftedDefect V word direction = liftedDefect V' word direction := by
  cases direction <;> simp only [liftedDefect, hjet]

private theorem liftedDefect_of_jet_zero {d : ℕ} {g : LiftedFunction Tag d}
    {D : Set ℂ} {input : ℂ → ComplexSpace d}
    (V : LiftedEvaluation g D input) (hjet : V.jet = fun _ _ => 0)
    (word : List (ComplexDerivativeSlot d)) (direction : DefectDirection d) (z : ℂ) :
    liftedDefect V word direction z = 0 := by
  cases direction with
  | independent j =>
    simp [liftedDefect, hjet]
  | path =>
    simp [liftedDefect, hjet]

private theorem underPrefix_transition_parent {p : Fin m} {π : Space p.val}
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p π R)
    {t : TransitionRequest m} (ht : t ∈ R.transitions) :
    UnderPrefix p π ⟨t.band.castSucc, t.prefixValues⟩ := by
  obtain ⟨hband, hpref⟩ := hR.2 t ht
  exact ⟨hband, fun j => hpref ⟨j.val, lt_of_lt_of_le j.isLt hband⟩ j.isLt⟩

private theorem underPrefix_transition_child {p : Fin m} {π : Space p.val}
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p π R)
    {t : TransitionRequest m} (ht : t ∈ R.transitions) (a : ℝ) :
    UnderPrefix p π (PacketLabel.child t.band t.prefixValues a) := by
  obtain ⟨hband, hpref⟩ := hR.2 t ht
  refine ⟨Nat.le_succ_of_le hband, fun j => ?_⟩
  have hj : j.val < t.band.val := lt_of_lt_of_le j.isLt hband
  have hcast : (⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_succ_of_le hband)⟩ : Fin (t.band.val + 1)) =
      (⟨j.val, hj⟩ : Fin t.band.val).castSucc := rfl
  change (PacketLabel.child t.band t.prefixValues a).2
    ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_succ_of_le hband)⟩ = π j
  unfold PacketLabel.child
  dsimp only
  rw [hcast, Fin.snoc_castSucc]
  exact hpref ⟨j.val, hj⟩ j.isLt

private theorem jet_eventuallyEq {d : ℕ} {f g : ComplexSpace d → ℂ}
    {x : ComplexSpace d} (h : f =ᶠ[𝓝 x] g) (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word f =ᶠ[𝓝 x] complexIndependentJet word g := by
  induction word with
  | nil => exact h
  | cons _ rest ih =>
    filter_upwards [ih.fderiv (𝕜 := ℝ)] with y hy
    simp only [complexIndependentJet, hy]

private theorem jet_eqOn {d : ℕ} {f g : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hfg : EqOn f g U)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet word f x = complexIndependentJet word g x :=
  (jet_eventuallyEq (by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hfg hy) word).self_of_nhds

private theorem formula_eval_sum {Q : PacketCore Tag F n b}
    (v : PacketAtom Q → ComplexSpace (n + k) → ℂ) (fs : List (PacketFormula Q))
    (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).eval v x = (fs.map fun f => f.eval v x).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change f.eval v x + (PacketFormula.sum fs).eval v x = f.eval v x + _
    rw [ih]
    rfl

private theorem formula_atoms_sum {Q : PacketCore Tag F n b}
    (fs : List (PacketFormula Q)) :
    (PacketFormula.sum fs).atoms = fs.flatMap PacketFormula.atoms := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [PacketFormula.sum, List.foldr_cons, PacketFormula.atoms, List.flatMap_cons]
    rw [← PacketFormula.sum, ih]

private def transition_childTerm {Q : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (α : Space j.val) (t : ℝ) : PacketFormula Q :=
  PacketFormula.mul
    (PacketFormula.exp (PacketFormula.mul (PacketFormula.constant (-(t : ℂ)))
      (PacketFormula.exp (PacketFormula.atom (PacketAtom.logarithm sign j j)))))
    (PacketFormula.atom (PacketAtom.raw sign (PacketLabel.child j α t)))

private theorem transition_formula_eq {Q : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (α : Space j.val) (terms : List ℝ) :
    PacketFormula.transition sign j α terms =
      PacketFormula.sub (PacketFormula.atom (PacketAtom.raw sign ⟨j.castSucc, α⟩))
        (PacketFormula.sum (terms.map (transition_childTerm (Q := Q) sign j α))) := rfl

private theorem mem_atoms_parent {Q : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (α : Space j.val) (terms : List ℝ) :
    PacketAtom.raw (C := Q) sign ⟨j.castSucc, α⟩ ∈
      (PacketFormula.transition sign j α terms).atoms := by
  simp [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]

private theorem mem_atoms_child {Q : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (α : Space j.val) (terms : List ℝ) {a : ℝ} (ha : a ∈ terms) :
    PacketAtom.raw (C := Q) sign (PacketLabel.child j α a) ∈
      (PacketFormula.transition sign j α terms).atoms := by
  rw [transition_formula_eq]
  simp only [PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms, List.nil_append]
  rw [formula_atoms_sum]
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨a, ha, rfl⟩, ?_⟩)
  simp [transition_childTerm, PacketFormula.atoms]

private theorem mem_atoms_log {Q : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (α : Space j.val) (terms : List ℝ) {a : ℝ} (ha : a ∈ terms) :
    PacketAtom.logarithm (C := Q) sign j j ∈
      (PacketFormula.transition sign j α terms).atoms := by
  rw [transition_formula_eq]
  simp only [PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms, List.nil_append]
  rw [formula_atoms_sum]
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨a, ha, rfl⟩, ?_⟩)
  simp [transition_childTerm, PacketFormula.atoms]

private theorem transition_formula_eval {Q : PacketCore Tag F n b}
    (v : PacketAtom Q → ComplexSpace (n + k) → ℂ) (sign : Bool) (p : Fin m)
    (α : Space p.val) (terms : List ℝ) (x : ComplexSpace (n + k)) :
    (PacketFormula.transition sign p α terms).eval v x =
      v (.raw sign ⟨p.castSucc, α⟩) x -
        (terms.map fun (t : ℝ) =>
          Complex.exp ((-(t : ℂ)) * Complex.exp (v (.logarithm sign p p) x)) *
            v (.raw sign (PacketLabel.child p α t)) x).sum := by
  simp only [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg, PacketFormula.eval,
    formula_eval_sum, List.map_map, Function.comp_def]
  ring

private theorem listSum_subtype {M : Type} [AddCommMonoid M]
    (s : Finset ℝ) (g : ℝ → M) :
    (s.toList.map g).sum = ∑ a : s, g a.1 := by
  rw [Finset.sum_map_toList, ← Finset.sum_coe_sort]

private def castRepresentative {d : ℕ} {f g : LiftedFunction Tag d} (h : f = g)
    (r : f.Representative) : g.Representative :=
  cast (congrArg LiftedFunction.Representative h) r

private theorem castRepresentative_domain {d : ℕ} {f g : LiftedFunction Tag d} (h : f = g)
    (r : f.Representative) :
    g.domain (castRepresentative h r) = f.domain r := by
  cases h; rfl

private theorem castRepresentative_tag {d : ℕ} {f g : LiftedFunction Tag d} (h : f = g)
    (r : f.Representative) :
    g.tag (castRepresentative h r) = f.tag r := by
  cases h; rfl

private theorem castRepresentative_value {d : ℕ} {f g : LiftedFunction Tag d} (h : f = g)
    (r : f.Representative) :
    g.value (castRepresentative h r) = f.value r := by
  cases h; rfl

private theorem preparedSubtree_room {C Q : PacketCore Tag F n b}
    (M : PreparedPacketEvaluationMap C Q) {S W : PacketRequest m n k b}
    (hW : (M.prepare S).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι) (i : ι) (sign : Bool) (j : Fin m) :
    ((A.weaken (PacketRequest.overlay_refines_right
        ((M.refines S).trans hW)) rfl).test i).geometry.room sign j =
      (A.test i).geometry.room sign j :=
  (A.test i).weaken_room_of_backstep
    (PacketRequest.overlay_refines_right ((M.refines S).trans hW)) rfl sign j

private def preparedSubtree_transition {C Q : PacketCore Tag F n b}
    (M : PreparedPacketEvaluationMap C Q) (p : Fin m) (π : Space p.val)
    {R W : PacketRequest m n k b} (hR : PrefixTailRequest p π R)
    (hW : (M.prepare (tailRequested p π R)).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (B' : DifferentiatedPacketBounds
      (A.weaken (PacketRequest.overlay_refines_right
        ((M.refines (tailRequested p π R)).trans hW)) rfl)
      (fun i => preparedOverlayEvaluation M.prepare M.refines M.evaluateOn hW (E i)))
    (hlog : Q.logarithm = C.logarithm)
    (t : TransitionRequest m) (ht : t ∈ (tailRequested p π R).transitions) :
    TailTransitionOn (tailRequested p π R) (restrictedPacketAtlas Q p π) A E
      (fun i => preparedSubtreeEval M p π hW (E i)) t B'.threshold B'.constant :=
  let U := B'.transition t ht
  let V := restrictedPacketAtlas Q p π
  have hparent_pre : UnderPrefix p π ⟨t.band.castSucc, t.prefixValues⟩ :=
    underPrefix_transition_parent hR ht
  have hparent_eq : Q.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩ =
      V.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩ :=
    (restrictedRaw_of_under (Bg := Q.toPacketAtlas) hparent_pre).symm
  have hchild_pre : ∀ a : ℝ, UnderPrefix p π (PacketLabel.child t.band t.prefixValues a) :=
    underPrefix_transition_child hR ht
  have hchild_eq : ∀ a : ℝ, Q.raw t.sign (PacketLabel.child t.band t.prefixValues a) =
      V.raw t.sign (PacketLabel.child t.band t.prefixValues a) :=
    fun a => (restrictedRaw_of_under (Bg := Q.toPacketAtlas) (hchild_pre a)).symm
  have hlog_eq : Q.logarithm t.sign t.band t.band = C.logarithm t.sign t.band t.band := by
    rw [hlog]
  { truncation :=
      { cutoff := U.truncation.cutoff
        deeper := U.truncation.deeper
        terms := U.truncation.terms
        exact_terms := U.truncation.exact_terms }
    truncation_terms := U.truncation_terms
    remainder := fun i word z => (U.evaluation i).jet word z
    local_remainder := by
      intro i z hz
      let E' := M.evaluateOverlay hW (E i)
      let terms := U.truncation.terms
      let formula : PacketFormula Q :=
        PacketFormula.transition t.sign t.band t.prefixValues terms.toList
      obtain ⟨W0, v, hW0, hx, hreps, _, hjet⟩ := (U.evaluation i).local_formula z
        ⟨subtree_owner (A.test i) (preparedSubtreeEval M p π hW (E i)).room
          ((M.refines (tailRequested p π R)).trans hW) t.sign t.band .fringe hz.1, (subtree_start M hW _).trans hz.2.1, hz.2.2⟩
      obtain ⟨parent0, hptag0, hpdom0, hpeq0⟩ := hreps _
        (mem_atoms_parent t.sign t.band t.prefixValues terms.toList)
      have hptag' : (Q.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).tag parent0 =
          (E i).lift t.sign t.band := by
        have h1 : (Q.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).tag parent0 =
            E'.lift t.sign t.band := hptag0.trans (E'.raw_lift t.sign t.band t.prefixValues)
        exact h1.trans (congrFun (congrFun (M.evaluateOverlay_lift hW (E i)) t.sign) t.band)
      by_cases hterms : terms = ∅
      · have hzdom : z ∈ ((A.test i).geometry.room t.sign t.band).domain :=
          ((A.test i).ownerRegion_onTail_subset (preparedSubtreeEval M p π hW (E i)).room t.sign t.band .fringe hz.1).1
        obtain ⟨_, rate, _, hzU, hrtag, hloc⟩ :=
          ((E i).logarithm t.sign t.band t.band).locally_represented z hzdom
        have hxin : (A.test i).input z ∈
            (C.logarithm t.sign t.band t.band).domain rate :=
          (hloc z ⟨hzU, hzdom⟩).1
        let Wset := W0 ∩ (C.logarithm t.sign t.band t.band).domain rate
        let childFun : ∀ a : terms,
            (V.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).Representative :=
          fun a => (Finset.notMem_empty a.1 (hterms ▸ a.2)).elim
        refine ⟨Wset, castRepresentative hparent_eq parent0, childFun, rate,
          hW0.inter ((C.logarithm t.sign t.band t.band).domain_open rate), ⟨hx, hxin⟩,
          ?_, ?_, ?_, inter_subset_right,
          hrtag.trans ((E i).logarithm_lift t.sign t.band t.band), ?_⟩
        · rw [castRepresentative_domain hparent_eq parent0]
          exact inter_subset_left.trans hpdom0
        · rw [castRepresentative_tag hparent_eq parent0]
          exact hptag'
        · intro a
          exact (Finset.notMem_empty a.1 (hterms ▸ a.2)).elim
        · intro word
          rw [hjet word]
          refine jet_eqOn (hW0.inter
            ((C.logarithm t.sign t.band t.band).domain_open rate)) ?_ word ⟨hx, hxin⟩
          intro x hxW
          have hformula_val : formula.eval v x =
              (V.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).value
                (castRepresentative hparent_eq parent0) x - 0 := by
            rw [transition_formula_eval, hpeq0 hxW.1,
              show terms.toList = [] from Finset.toList_eq_nil.mpr hterms,
              List.map_nil, List.sum_nil, castRepresentative_value hparent_eq parent0]
            rfl
          have hzero : (∑ a : terms,
              Complex.exp (-(a.val : ℂ) *
                Complex.exp ((C.logarithm t.sign t.band t.band).value rate x)) *
                (V.raw t.sign
                  (PacketLabel.child t.band t.prefixValues a.val)).value (childFun a) x) = 0 := by
            have : IsEmpty (↥terms) := ⟨fun a => (Finset.notMem_empty a.1 (hterms ▸ a.2)).elim⟩
            exact Fintype.sum_empty _
          exact hformula_val.trans (congrArg
            (fun s => (V.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).value
              (castRepresentative hparent_eq parent0) x - s)
            hzero.symm)
      · have hne : terms.Nonempty := Finset.nonempty_iff_ne_empty.mpr hterms
        obtain ⟨a0, ha0⟩ := hne
        obtain ⟨rate0, hrtag0, hrdom0, hreq0⟩ := hreps _
          (mem_atoms_log t.sign t.band t.prefixValues terms.toList
            (Finset.mem_toList.mpr ha0))
        have hrtag' : (C.logarithm t.sign t.band t.band).tag
            (castRepresentative hlog_eq rate0) = (E i).lift t.sign t.band := by
          rw [castRepresentative_tag hlog_eq rate0]
          have h1 : (Q.logarithm t.sign t.band t.band).tag rate0 = E'.lift t.sign t.band :=
            hrtag0.trans (E'.logarithm_lift t.sign t.band t.band)
          exact h1.trans (congrFun (congrFun (M.evaluateOverlay_lift hW (E i)) t.sign) t.band)
        have hchild_mem (a : terms) :
            PacketAtom.raw t.sign (PacketLabel.child t.band t.prefixValues a.val) ∈
              formula.atoms :=
          mem_atoms_child t.sign t.band t.prefixValues terms.toList
            (Finset.mem_toList.mpr a.property)
        choose child0 hctag0 hcdom0 hceq0 using fun a => hreps _ (hchild_mem a)
        refine ⟨W0, castRepresentative hparent_eq parent0,
          fun a => castRepresentative (hchild_eq a.val) (child0 a),
          castRepresentative hlog_eq rate0, hW0, hx, ?_, ?_, ?_, ?_, hrtag', ?_⟩
        · rw [castRepresentative_domain hparent_eq parent0]
          exact hpdom0
        · rw [castRepresentative_tag hparent_eq parent0]
          exact hptag'
        · intro a
          refine ⟨?_, ?_⟩
          · rw [castRepresentative_domain (hchild_eq a.val) (child0 a)]
            exact hcdom0 a
          · rw [castRepresentative_tag (hchild_eq a.val) (child0 a)]
            have hlift_eq :
                ((preparedSubtreeEval M p π hW (E i)).raw t.sign
                  (PacketLabel.child t.band t.prefixValues a.val)).lift =
                (E'.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).lift := by
              change (preparedTailRaw M p π hW (E i) t.sign
                (PacketLabel.child t.band t.prefixValues a.val)).lift = _
              unfold preparedTailRaw
              rw [dite_eq_left (hchild_pre a.val)]
              rfl
            rw [hlift_eq]
            exact hctag0 a
        · rw [castRepresentative_domain hlog_eq rate0]
          exact hrdom0
        · intro word
          rw [hjet word]
          refine jet_eqOn hW0 ?_ word hx
          intro x hxW
          rw [transition_formula_eval, hpeq0 hxW]
          have hsum :
              (terms.toList.map fun (a : ℝ) =>
                Complex.exp ((-(a : ℂ)) * Complex.exp (v (.logarithm t.sign t.band t.band) x)) *
                  v (.raw t.sign (PacketLabel.child t.band t.prefixValues a)) x).sum =
              ∑ a : terms,
                Complex.exp (-(a.val : ℂ) *
                  Complex.exp ((C.logarithm t.sign t.band t.band).value
                    (castRepresentative hlog_eq rate0) x)) *
                  (V.raw t.sign
                    (PacketLabel.child t.band t.prefixValues a.val)).value
                    (castRepresentative (hchild_eq a.val) (child0 a)) x := by
            rw [listSum_subtype]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [hreq0 hxW, hceq0 a hxW, castRepresentative_value hlog_eq rate0,
              castRepresentative_value (hchild_eq a.val) (child0 a)]
            rfl
          rw [hsum, castRepresentative_value hparent_eq parent0]
          rfl
    estimate := fun i word hw z hz => U.estimate i word hw z
      ⟨subtree_owner (A.test i) (preparedSubtreeEval M p π hW (E i)).room
          ((M.refines (tailRequested p π R)).trans hW) t.sign t.band .fringe hz.1, (subtree_start M hW _).trans hz.2.1, hz.2.2⟩ }

private def pulledBackValue {C Q : PacketCore Tag F n b}
    {S W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    {_B : DifferentiatedPacketBounds A E}
    {hSW : (S.overlay W).Refines W}
    {E' : ∀ i, PacketEvaluation Q ((A.weaken hSW rfl).test i)}
    {B' : DifferentiatedPacketBounds (A.weaken hSW rfl) E'}
    (s' : PacketSourceIndex B'.toUniformPacketBounds) (z : ℂ) : ℂ :=
  if z ∈ ((A.weaken hSW rfl).test s'.member).sourceRegion B'.threshold s'.sign s'.band s'.atom then
    s'.term.value z
  else 0

private theorem pulledBackValue_active {C Q : PacketCore Tag F n b}
    {S W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    {B : DifferentiatedPacketBounds A E}
    {hSW : (S.overlay W).Refines W}
    {E' : ∀ i, PacketEvaluation Q ((A.weaken hSW rfl).test i)}
    {B' : DifferentiatedPacketBounds (A.weaken hSW rfl) E'}
    (s' : PacketSourceIndex B'.toUniformPacketBounds) {z : ℂ}
    (hne : pulledBackValue (E := E) (_B := B) s' z ≠ 0) :
    z ∈ s'.active := by
  unfold pulledBackValue at hne
  by_cases hc : z ∈ ((A.weaken hSW rfl).test s'.member).sourceRegion B'.threshold s'.sign s'.band s'.atom
  · rw [ite_eq_left hc] at hne
    exact ⟨hc, hne⟩
  · exfalso
    apply hne
    rw [ite_eq_right hc]

private def pulledBackMechanism {C Q : PacketCore Tag F n b}
    {S W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    {B : DifferentiatedPacketBounds A E}
    {hSW : (S.overlay W).Refines W}
    {E' : ∀ i, PacketEvaluation Q ((A.weaken hSW rfl).test i)}
    {B' : DifferentiatedPacketBounds (A.weaken hSW rfl) E'}
    (hB' : PreparedBoundsOutput B B')
    (s' : PacketSourceIndex B'.toUniformPacketBounds) :
    SourceMechanism C s'.band :=
  if hnone : s'.term.mechanism.joinIndex = none then
    (hB'.sources s' hnone).choose_spec.2.2.2.1 ▸ (hB'.sources s' hnone).choose.term.mechanism
  else
    match s'.term.mechanism with
    | .join j' hj' => .join j' hj'
    | .cutoff _ r hr _ _ _ _ => .join r hr

private theorem joinIndex_eq_rec {C : PacketCore Tag F n b} {j₁ j₂ : Fin m}
    (h : j₁ = j₂) (mch : SourceMechanism C j₁) :
    (h ▸ mch).joinIndex = mch.joinIndex := by
  cases h; rfl

private theorem region_eq_of_eq {C : PacketCore Tag F n b}
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι}
    (E : ∀ i, PacketEvaluation C (A.test i))
    {i₁ i₂ : ι} {sign₁ sign₂ : Bool} {j₁ j₂ : Fin m}
    (hi : i₁ = i₂) (hsign : sign₁ = sign₂) (hj : j₁ = j₂)
    (mch : SourceMechanism C j₁) :
    (hj ▸ mch).region (E i₂) sign₂ = mch.region (E i₁) sign₁ := by
  cases hi; cases hsign; cases hj; rfl

private theorem baseline_eq_of_eq {C : PacketCore Tag F n b}
    {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι)
    {i₁ i₂ : ι} {sign₁ sign₂ : Bool} {j₁ j₂ : Fin m}
    (hi : i₁ = i₂) (hsign : sign₁ = sign₂) (hj : j₁ = j₂)
    (mch : SourceMechanism C j₁) (z : ℂ) :
    (hj ▸ mch).baseline sign₂ (A.test i₂) z = mch.baseline sign₁ (A.test i₁) z := by
  cases hi; cases hsign; cases hj; rfl

private theorem pulledBackMechanism_joinIndex {C Q : PacketCore Tag F n b}
    {S W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    {B : DifferentiatedPacketBounds A E}
    {hSW : (S.overlay W).Refines W}
    {E' : ∀ i, PacketEvaluation Q ((A.weaken hSW rfl).test i)}
    {B' : DifferentiatedPacketBounds (A.weaken hSW rfl) E'}
    (hB' : PreparedBoundsOutput B B')
    (s' : PacketSourceIndex B'.toUniformPacketBounds) :
    (pulledBackMechanism hB' s').joinIndex = s'.term.mechanism.joinIndex := by
  unfold pulledBackMechanism
  by_cases hnone : s'.term.mechanism.joinIndex = none
  · rw [dite_eq_left hnone, joinIndex_eq_rec, (hB'.sources s' hnone).choose_spec.1, hnone]
  · rw [dite_eq_right hnone]
    cases hm : s'.term.mechanism with
    | cutoff _ _ _ _ _ _ _ =>
      exact False.elim (hnone (by simp [hm, SourceMechanism.joinIndex]))
    | join j' hj' =>
      simp [SourceMechanism.joinIndex]

/-- Construct a single `PacketSource` on `E i` at the merged threshold from a
source index `s'` of `B'`, using `hB'.sources` in the cutoff case and `.join`
directly in the join case. -/
private def pulledBackPacketSource {C Q : PacketCore Tag F n b}
    {S W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    {B : DifferentiatedPacketBounds A E}
    {hSW : (S.overlay W).Refines W}
    {E' : ∀ i, PacketEvaluation Q ((A.weaken hSW rfl).test i)}
    {B' : DifferentiatedPacketBounds (A.weaken hSW rfl) E'}
    (hB' : PreparedBoundsOutput B B')
    (s' : PacketSourceIndex B'.toUniformPacketBounds) :
    PacketSource (E s'.member) s'.sign s'.band
      { comparisons := B.threshold.comparisons ++ B'.threshold.comparisons } where
  mechanism := pulledBackMechanism hB' s'
  value := pulledBackValue (E := E) (_B := B) s'
  support := by
    intro z hz
    have hza' : z ∈ s'.active :=
      pulledBackValue_active (E := E) (B := B) s' (Function.mem_support.mp hz)
    unfold pulledBackMechanism
    by_cases hnone : s'.term.mechanism.joinIndex = none
    · rw [dite_eq_left hnone]
      let hs := hB'.sources s' hnone
      let s := hs.choose
      have hs_spec := hs.choose_spec
      have hza : z ∈ s.active := hs_spec.2.2.2.2.1 hza'
      have hsupp : z ∈ s.term.mechanism.region (E s.member) s.sign :=
        s.term.support (Function.mem_support.mpr hza.2)
      rw [region_eq_of_eq E hs_spec.2.1 hs_spec.2.2.1 hs_spec.2.2.2.1]
      exact hsupp
    · rw [dite_eq_right hnone]
      cases hm : s'.term.mechanism with
      | cutoff _ _ _ _ _ _ _ =>
        exact False.elim (hnone (by simp [hm, SourceMechanism.joinIndex]))
      | join j' hj' =>
        have hsupp : z ∈ s'.term.mechanism.region (E' s'.member) s'.sign :=
          s'.term.support (Function.mem_support.mpr hza'.2)
        rw [hm] at hsupp
        exact (A.test s'.member).weaken_collar_subset hSW (sign := s'.sign) (j := j') hsupp
  cost := if hnone : s'.term.mechanism.joinIndex = none then
      (hB'.sources s' hnone).choose.term.cost
    else s'.term.cost
  costLower := if hnone : s'.term.mechanism.joinIndex = none then
      (hB'.sources s' hnone).choose.term.costLower
    else s'.term.costLower
  costLower_positive := by
    split_ifs with hnone
    · exact (hB'.sources s' hnone).choose.term.costLower_positive
    · exact s'.term.costLower_positive
  cost_comparison := by
    intro z hz hready hne
    have hza' : z ∈ s'.active := pulledBackValue_active (E := E) (B := B) s' hne
    unfold pulledBackMechanism
    by_cases hnone : s'.term.mechanism.joinIndex = none
    · simp only [dite_eq_left hnone]
      let hs := hB'.sources s' hnone
      let s := hs.choose
      have hs_spec := hs.choose_spec
      have hza : z ∈ s.active := hs_spec.2.2.2.2.1 hza'
      have hcomp := s.term.cost_comparison z (PacketSourceIndex.mem_room_of_mem_active hza) (PacketSourceIndex.ready_of_mem_active hza) hza.2
      rw [baseline_eq_of_eq A hs_spec.2.1 hs_spec.2.2.1 hs_spec.2.2.2.1]
      exact hcomp
    · simp only [dite_eq_right hnone]
      cases hm : s'.term.mechanism with
      | cutoff _ _ _ _ _ _ _ =>
        exact False.elim (hnone (by simp [hm, SourceMechanism.joinIndex]))
      | join j' hj' =>
        have hcomp := s'.term.cost_comparison z (PacketSourceIndex.mem_room_of_mem_active hza') (PacketSourceIndex.ready_of_mem_active hza') hza'.2
        rw [hm] at hcomp
        exact hcomp
  cost_positive := by
    intro z _ _ hne
    have hza' : z ∈ s'.active := pulledBackValue_active (E := E) (B := B) s' hne
    split_ifs with hnone
    · have hza := (hB'.sources s' hnone).choose_spec.2.2.2.2.1 hza'
      exact (hB'.sources s' hnone).choose.term.cost_positive z (PacketSourceIndex.mem_room_of_mem_active hza) (PacketSourceIndex.ready_of_mem_active hza) hza.2
    · exact s'.term.cost_positive z (PacketSourceIndex.mem_room_of_mem_active hza') (PacketSourceIndex.ready_of_mem_active hza') hza'.2
  prefactor := s'.term.prefactor
  prefactor_positive := s'.term.prefactor_positive
  precision := s'.term.precision
  precision_positive := s'.term.precision_positive
  estimate := by
    intro z hz hready
    have hr' : B'.threshold.Ready (A.test s'.member).path z.re :=
      fun e he => hready e (List.mem_append_right _ he)
    by_cases active : z ∈ ((A.weaken hSW rfl).test s'.member).sourceRegion B'.threshold s'.sign s'.band s'.atom
    · have hval_eq : pulledBackValue (E := E) (_B := B) s' z = s'.term.value z :=
        if_pos active
      rw [hval_eq]
      split_ifs with hnone
      · by_cases hvz : s'.term.value z = 0
        · rw [hvz, norm_zero]
          exact mul_nonneg s'.term.prefactor_positive.le (Real.exp_pos _).le
        · have hza' : z ∈ s'.active := ⟨active, hvz⟩
          rw [← (hB'.sources s' hnone).choose_spec.2.2.2.2.2 z hza']
          exact s'.term.estimate z (by rw [overlay_family_room]; exact hz) hr'
      · exact s'.term.estimate z (by rw [overlay_family_room]; exact hz) hr'
    · unfold pulledBackValue
      rw [if_neg active, norm_zero]
      exact mul_nonneg s'.term.prefactor_positive.le (Real.exp_pos _).le

private theorem pulledBackPacketSource_value_of_ready {C Q : PacketCore Tag F n b}
    {S W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    {B : DifferentiatedPacketBounds A E}
    {hSW : (S.overlay W).Refines W}
    {E' : ∀ i, PacketEvaluation Q ((A.weaken hSW rfl).test i)}
    {B' : DifferentiatedPacketBounds (A.weaken hSW rfl) E'}
    (hB' : PreparedBoundsOutput B B')
    (s' : PacketSourceIndex B'.toUniformPacketBounds)
    {z : ℂ} (hz : z ∈ ((A.weaken hSW rfl).test s'.member).sourceRegion B'.threshold s'.sign s'.band s'.atom) :
    (pulledBackPacketSource hB' s').value z = s'.term.value z := by
  change pulledBackValue (E := E) (_B := B) s' z = s'.term.value z
  exact if_pos hz

private theorem pulledBackPacketSource_precision {C Q : PacketCore Tag F n b}
    {S W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    {B : DifferentiatedPacketBounds A E}
    {hSW : (S.overlay W).Refines W}
    {E' : ∀ i, PacketEvaluation Q ((A.weaken hSW rfl).test i)}
    {B' : DifferentiatedPacketBounds (A.weaken hSW rfl) E'}
    (hB' : PreparedBoundsOutput B B')
    (s' : PacketSourceIndex B'.toUniformPacketBounds) :
    min B.sourcePrecision B'.sourcePrecision ≤ (pulledBackPacketSource hB' s').precision :=
  (min_le_right _ _).trans
    (B'.source_precision s'.member s'.sign s'.band s'.atom s'.requested s'.word
      s'.word_requested s'.direction s'.index)

private theorem pulledBackPacketSource_prefactor {C Q : PacketCore Tag F n b}
    {S W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    {B : DifferentiatedPacketBounds A E}
    {hSW : (S.overlay W).Refines W}
    {E' : ∀ i, PacketEvaluation Q ((A.weaken hSW rfl).test i)}
    {B' : DifferentiatedPacketBounds (A.weaken hSW rfl) E'}
    (hB' : PreparedBoundsOutput B B')
    (s' : PacketSourceIndex B'.toUniformPacketBounds) :
    (pulledBackPacketSource hB' s').prefactor ≤ max B.constant B'.constant :=
  (B'.source_prefactor s'.member s'.sign s'.band s'.atom s'.requested s'.word
    s'.word_requested s'.direction s'.index).trans (le_max_right _ _)

private theorem pulledBackPacketSource_costLower {C Q : PacketCore Tag F n b}
    {S W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    {B : DifferentiatedPacketBounds A E}
    {hSW : (S.overlay W).Refines W}
    {E' : ∀ i, PacketEvaluation Q ((A.weaken hSW rfl).test i)}
    {B' : DifferentiatedPacketBounds (A.weaken hSW rfl) E'}
    (hB' : PreparedBoundsOutput B B')
    (s' : PacketSourceIndex B'.toUniformPacketBounds) :
    min B.sourcePrecision B'.sourcePrecision ≤ (pulledBackPacketSource hB' s').costLower := by
  change min B.sourcePrecision B'.sourcePrecision ≤
    if hnone : s'.term.mechanism.joinIndex = none then
      (hB'.sources s' hnone).choose.term.costLower
    else s'.term.costLower
  split_ifs with hnone
  · let s := (hB'.sources s' hnone).choose
    exact (min_le_left _ _).trans
      (B.source_cost_lower s.member s.sign s.band s.atom s.requested s.word
        s.word_requested s.direction s.index)
  · exact (min_le_right _ _).trans
      (B'.source_cost_lower s'.member s'.sign s'.band s'.atom s'.requested s'.word
        s'.word_requested s'.direction s'.index)

private theorem pulledBackPacketSource_base {C Q : PacketCore Tag F n b}
    {S W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    {B : DifferentiatedPacketBounds A E}
    {hSW : (S.overlay W).Refines W}
    {E' : ∀ i, PacketEvaluation Q ((A.weaken hSW rfl).test i)}
    {B' : DifferentiatedPacketBounds (A.weaken hSW rfl) E'}
    (hB' : PreparedBoundsOutput B B')
    (s' : PacketSourceIndex B'.toUniformPacketBounds)
    (hq : (pulledBackPacketSource hB' s').mechanism.joinIndex = none) :
    ∃ s : PacketSourceIndex B.toUniformPacketBounds, s.term.mechanism.joinIndex = none ∧
      s.member = s'.member ∧ s.sign = s'.sign ∧ s.band = s'.band ∧
      ∀ z ∈ ((A.test s'.member).geometry.room s'.sign s'.band).domain,
        ({ comparisons := B.threshold.comparisons ++ B'.threshold.comparisons } :
          RateThreshold m).Ready (A.test s'.member).path z.re →
        (pulledBackPacketSource hB' s').value z ≠ 0 →
          z ∈ s.active ∧ (pulledBackPacketSource hB' s').cost z = s.term.cost z := by
  have hnone : s'.term.mechanism.joinIndex = none := by
    rw [← pulledBackMechanism_joinIndex hB' s']
    exact hq
  let hs := hB'.sources s' hnone
  let s := hs.choose
  have hs_spec := hs.choose_spec
  refine ⟨s, hs_spec.1, hs_spec.2.1, hs_spec.2.2.1, hs_spec.2.2.2.1, ?_⟩
  intro z _ _ hne
  have hza' : z ∈ s'.active := pulledBackValue_active (E := E) (B := B) s' hne
  refine ⟨hs_spec.2.2.2.2.1 hza', ?_⟩
  change (if hnone' : s'.term.mechanism.joinIndex = none then
      (hB'.sources s' hnone').choose.term.cost
    else s'.term.cost) z = s.term.cost z
  rw [dite_eq_left hnone]

private theorem pulledBackPacketSource_join {C Q : PacketCore Tag F n b}
    {S W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    {B : DifferentiatedPacketBounds A E}
    {hSW : (S.overlay W).Refines W}
    {E' : ∀ i, PacketEvaluation Q ((A.weaken hSW rfl).test i)}
    {B' : DifferentiatedPacketBounds (A.weaken hSW rfl) E'}
    (hB' : PreparedBoundsOutput B B')
    (s' : PacketSourceIndex B'.toUniformPacketBounds) (j' : Fin m)
    (hq : (pulledBackPacketSource hB' s').mechanism.joinIndex = some j') :
    ∃ s : PacketSourceIndex B.toUniformPacketBounds, s.term.mechanism.joinIndex = some j' ∧
      s.member = s'.member ∧ s.sign = s'.sign ∧ s.band = s'.band ∧
      (∀ z ∈ ((A.test s'.member).geometry.room s'.sign s'.band).domain,
        ({ comparisons := B.threshold.comparisons ++ B'.threshold.comparisons } :
          RateThreshold m).Ready (A.test s'.member).path z.re →
        (pulledBackPacketSource hB' s').value z ≠ 0 → z ∈ s.active) ∧
      B.joinReserve * (s.term.precision * s.term.costLower) ≤
        B'.joinReserve * ((pulledBackPacketSource hB' s').precision *
          (pulledBackPacketSource hB' s').costLower) := by
  have hsome : s'.term.mechanism.joinIndex = some j' := by
    rw [← pulledBackMechanism_joinIndex hB' s']
    exact hq
  have hnot_none : s'.term.mechanism.joinIndex ≠ none := by
    rw [hsome]
    exact Option.some_ne_none j'
  obtain ⟨s, hs_join, hs_mem, hs_sign, hs_band, hs_act, hs_res⟩ := hB'.joins s' j' hsome
  refine ⟨s, hs_join, hs_mem, hs_sign, hs_band, ?_, ?_⟩
  · intro z _ _ hne
    exact hs_act (pulledBackValue_active (E := E) (B := B) s' hne)
  · change B.joinReserve * (s.term.precision * s.term.costLower) ≤
      B'.joinReserve * (s'.term.precision *
        (if hnone : s'.term.mechanism.joinIndex = none then
          (hB'.sources s' hnone).choose.term.costLower
        else s'.term.costLower))
    rw [dite_eq_right hnot_none]
    exact hs_res

private def preparedSubtreeSourcesPrefix {C Q : PacketCore Tag F n b}
    (M : PreparedPacketEvaluationMap C Q) (p : Fin m) (π : Space p.val)
    {R W : PacketRequest m n k b}
    (hW : (M.prepare (tailRequested p π R)).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E)
    (B' : DifferentiatedPacketBounds
      (A.weaken (PacketRequest.overlay_refines_right
        ((M.refines (tailRequested p π R)).trans hW)) rfl)
      (fun i => preparedOverlayEvaluation M.prepare M.refines M.evaluateOn hW (E i)))
    (hB' : PreparedBoundsOutput B B')
    (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (hα : (tailRequested p π R).RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (word : List (ComplexDerivativeSlot (n + k)))
    (hw : word ∈ (tailRequested p π R).derivatives)
    (direction : DefectDirection (n + k))
    (hpre : UnderPrefix p π ⟨j.castSucc, α⟩) :
    TailSourcesOn (preparedSubtreeEval M p π hW (E i)) sign j α word direction
      { comparisons := B.threshold.comparisons ++ B'.threshold.comparisons } :=
  let atom : PacketAtom Q := .raw sign ⟨j.castSucc, α⟩
  have hreq : RequestedSourceObject ((tailRequested p π R).overlay W) sign j atom :=
    Or.inl ⟨α, rfl, hα⟩
  let dec := B'.sources i sign j atom hreq word hw direction
  let idx (q : Fin dec.count) : PacketSourceIndex B'.toUniformPacketBounds :=
    { member := i
      sign := sign
      band := j
      atom := atom
      requested := hreq
      word := word
      word_requested := hw
      direction := direction
      index := q }
  have region :
      ((A.test i).onTail (tailRequested p π R) (preparedSubtreeEval M p π hW (E i)).room).mainRegion
        (tailRequested p π R) ⟨B.threshold.comparisons ++ B'.threshold.comparisons⟩ sign j α ⊆
      ((A.weaken (PacketRequest.overlay_refines_right
        ((M.refines (tailRequested p π R)).trans hW)) rfl).test i).sourceRegion
          B'.threshold sign j atom :=
    fun _ hz =>
      let sub := subtree_owner (A.test i) (preparedSubtreeEval M p π hW (E i)).room
        ((M.refines (tailRequested p π R)).trans hW)
      ⟨⟨sub sign j .band hz.1.1, (subtree_start M hW _).trans hz.1.2.1,
      fun e he => hz.1.2.2 e (List.mem_append_right _ he)⟩, PacketTest.mainDemandAt_mono sub hz.2⟩
  { count := dec.count
    cutoff := fun _ c => ⟨(E i).cutoffDomain c, (E i).cutoff c⟩
    source := fun q => pulledBackPacketSource hB' (idx q)
    domain := by
      intro z hz
      change z ∈ preparedTailDomain (M.evaluateOverlay hW (E i)) p π sign ⟨j.castSucc, α⟩
      rw [preparedTailDomain_prefix _ _ _ _ _ hpre]
      exact dec.atom_domain (region hz)
    exact_sum := by
      intro z hz
      have hjet : ((preparedSubtreeEval M p π hW (E i)).raw sign ⟨j.castSucc, α⟩).jet =
          ((M.evaluateOverlay hW (E i)).raw sign ⟨j.castSucc, α⟩).jet :=
        preparedTailRaw_jet_prefix M p π hW (E i) sign ⟨j.castSucc, α⟩ hpre
      rw [liftedDefect_eq_of_jet_eq _ _ hjet]
      have hsum := dec.exact_sum z (region hz)
      refine hsum.trans (Finset.sum_congr rfl fun q _ => ?_)
      exact (pulledBackPacketSource_value_of_ready hB' (idx q) (region hz)).symm
    root_count := dec.root_count }

private def preparedSubtreeSourcesOutside {C Q : PacketCore Tag F n b}
    (M : PreparedPacketEvaluationMap C Q) (p : Fin m) (π : Space p.val)
    {R W : PacketRequest m n k b}
    (hW : (M.prepare (tailRequested p π R)).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E)
    (B' : DifferentiatedPacketBounds
      (A.weaken (PacketRequest.overlay_refines_right
        ((M.refines (tailRequested p π R)).trans hW)) rfl)
      (fun i => preparedOverlayEvaluation M.prepare M.refines M.evaluateOn hW (E i)))
    (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (hα : (tailRequested p π R).RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k))
    (hpre : ¬ UnderPrefix p π ⟨j.castSucc, α⟩) :
    TailSourcesOn (preparedSubtreeEval M p π hW (E i)) sign j α word direction
      { comparisons := B.threshold.comparisons ++ B'.threshold.comparisons } where
  count := 0
  cutoff := Fin.elim0
  source := fun q => Fin.elim0 q
  domain := by
    intro z _
    change z ∈ preparedTailDomain (M.evaluateOverlay hW (E i)) p π sign ⟨j.castSucc, α⟩
    rw [preparedTailDomain_outside _ _ _ _ _ hpre]
    trivial
  exact_sum := by
    intro z _
    have hjet : ((preparedSubtreeEval M p π hW (E i)).raw sign ⟨j.castSucc, α⟩).jet =
        fun _ _ => 0 :=
      preparedTailRaw_jet_outside M p π hW (E i) sign ⟨j.castSucc, α⟩ hpre
    rw [liftedDefect_of_jet_zero _ hjet]
    simp
  root_count := fun _ => rfl

private def preparedSubtreeSources {C Q : PacketCore Tag F n b}
    (M : PreparedPacketEvaluationMap C Q) (p : Fin m) (π : Space p.val)
    {R W : PacketRequest m n k b}
    (hW : (M.prepare (tailRequested p π R)).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E)
    (B' : DifferentiatedPacketBounds
      (A.weaken (PacketRequest.overlay_refines_right
        ((M.refines (tailRequested p π R)).trans hW)) rfl)
      (fun i => preparedOverlayEvaluation M.prepare M.refines M.evaluateOn hW (E i)))
    (hB' : PreparedBoundsOutput B B')
    (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (hα : (tailRequested p π R).RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (word : List (ComplexDerivativeSlot (n + k)))
    (hw : word ∈ (tailRequested p π R).derivatives)
    (direction : DefectDirection (n + k)) :
    TailSourcesOn (preparedSubtreeEval M p π hW (E i)) sign j α word direction
      { comparisons := B.threshold.comparisons ++ B'.threshold.comparisons } :=
  if hpre : UnderPrefix p π ⟨j.castSucc, α⟩ then
    preparedSubtreeSourcesPrefix M p π hW A E B B' hB' i sign j α hα word hw direction hpre
  else
    preparedSubtreeSourcesOutside M p π hW A E B B' i sign j α hα word direction hpre

private theorem preparedSubtreeSources_of_under {C Q : PacketCore Tag F n b}
    (M : PreparedPacketEvaluationMap C Q) (p : Fin m) (π : Space p.val)
    {R W : PacketRequest m n k b}
    (hW : (M.prepare (tailRequested p π R)).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E)
    (B' : DifferentiatedPacketBounds
      (A.weaken (PacketRequest.overlay_refines_right
        ((M.refines (tailRequested p π R)).trans hW)) rfl)
      (fun i => preparedOverlayEvaluation M.prepare M.refines M.evaluateOn hW (E i)))
    (hB' : PreparedBoundsOutput B B')
    (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (hα : (tailRequested p π R).RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (word : List (ComplexDerivativeSlot (n + k)))
    (hw : word ∈ (tailRequested p π R).derivatives)
    (direction : DefectDirection (n + k))
    (hpre : UnderPrefix p π ⟨j.castSucc, α⟩) :
    preparedSubtreeSources M p π hW A E B B' hB' i sign j α hα word hw direction =
      preparedSubtreeSourcesPrefix M p π hW A E B B' hB' i sign j α hα word hw direction hpre := by
  unfold preparedSubtreeSources
  exact dite_eq_left hpre

private theorem preparedSubtreeSources_of_not_under {C Q : PacketCore Tag F n b}
    (M : PreparedPacketEvaluationMap C Q) (p : Fin m) (π : Space p.val)
    {R W : PacketRequest m n k b}
    (hW : (M.prepare (tailRequested p π R)).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E)
    (B' : DifferentiatedPacketBounds
      (A.weaken (PacketRequest.overlay_refines_right
        ((M.refines (tailRequested p π R)).trans hW)) rfl)
      (fun i => preparedOverlayEvaluation M.prepare M.refines M.evaluateOn hW (E i)))
    (hB' : PreparedBoundsOutput B B')
    (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (hα : (tailRequested p π R).RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (word : List (ComplexDerivativeSlot (n + k)))
    (hw : word ∈ (tailRequested p π R).derivatives)
    (direction : DefectDirection (n + k))
    (hpre : ¬ UnderPrefix p π ⟨j.castSucc, α⟩) :
    preparedSubtreeSources M p π hW A E B B' hB' i sign j α hα word hw direction =
      preparedSubtreeSourcesOutside M p π hW A E B B' i sign j α hα word direction hpre := by
  unfold preparedSubtreeSources
  exact dite_eq_right hpre

/-- A cutoff mechanism transported along an equality of bands keeps its cutoff rule. -/
private theorem cutoff_of_cast {C : PacketCore Tag F n b} {x y : Fin m} (h : x = y)
    (μ : SourceMechanism C x) (ν : SourceMechanism C y)
    (hμ : (h ▸ μ : SourceMechanism C y) = ν) (c : C.Cutoff)
    (hν : ∃ r' hr' hd' hl' cos' hc', ν = SourceMechanism.cutoff c r' hr' hd' hl' cos' hc') :
    ∃ r' hr' hd' hl' cos' hc', μ = SourceMechanism.cutoff c r' hr' hd' hl' cos' hc' := by
  obtain ⟨r, hr, hd, hl, cos, hc, rfl⟩ := hν
  cases h
  exact ⟨r, hr, hd, hl, cos, hc, hμ⟩

/-- A pulled-back source whose mechanism is a cutoff of rule `c` is the pullback of a cutoff
source of the packet with the same rule, member, sign, band and cost. -/
private theorem pulledBackPacketSource_rule {C Q : PacketCore Tag F n b}
    {S W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    {B : DifferentiatedPacketBounds A E}
    {hSW : (S.overlay W).Refines W}
    {E' : ∀ i, PacketEvaluation Q ((A.weaken hSW rfl).test i)}
    {B' : DifferentiatedPacketBounds (A.weaken hSW rfl) E'}
    (hB' : PreparedBoundsOutput B B')
    (s' : PacketSourceIndex B'.toUniformPacketBounds) (c : C.Cutoff)
    (μ : SourceMechanism C s'.band)
    (hμ : (pulledBackPacketSource hB' s').mechanism = μ)
    (hcut : ∃ r' hr' hd' hl' cos' hc', μ = SourceMechanism.cutoff c r' hr' hd' hl' cos' hc') :
    ∃ s : PacketSourceIndex B.toUniformPacketBounds,
      (∃ r' hr' hd' hl' cos' hc',
        s.term.mechanism = SourceMechanism.cutoff c r' hr' hd' hl' cos' hc') ∧
      s.member = s'.member ∧ s.sign = s'.sign ∧ s.band = s'.band ∧
      ∀ z ∈ ((A.test s'.member).geometry.room s'.sign s'.band).domain,
        ({ comparisons := B.threshold.comparisons ++ B'.threshold.comparisons } :
          RateThreshold m).Ready (A.test s'.member).path z.re →
        (pulledBackPacketSource hB' s').value z ≠ 0 →
          z ∈ s.active ∧ (pulledBackPacketSource hB' s').cost z = s.term.cost z := by
  by_cases hnone : s'.term.mechanism.joinIndex = none
  · let hs := hB'.sources s' hnone
    let s := hs.choose
    have hs_spec := hs.choose_spec
    have hpm : pulledBackMechanism hB' s' = hs_spec.2.2.2.1 ▸ s.term.mechanism := by
      unfold pulledBackMechanism
      exact dite_eq_left hnone
    refine ⟨s, cutoff_of_cast hs_spec.2.2.2.1 s.term.mechanism μ (hpm.symm.trans hμ) c hcut,
      hs_spec.2.1, hs_spec.2.2.1, hs_spec.2.2.2.1, ?_⟩
    intro z _ _ hne
    have hza' : z ∈ s'.active := pulledBackValue_active (E := E) (B := B) s' hne
    refine ⟨hs_spec.2.2.2.2.1 hza', ?_⟩
    change (if hnone' : s'.term.mechanism.joinIndex = none then
        (hB'.sources s' hnone').choose.term.cost
      else s'.term.cost) z = s.term.cost z
    rw [dite_eq_left hnone]
  · exfalso
    have h1 : (pulledBackPacketSource hB' s').mechanism.joinIndex =
        s'.term.mechanism.joinIndex :=
      pulledBackMechanism_joinIndex hB' s'
    rw [hμ] at h1
    obtain ⟨r', hr', hd', hl', cos', hc', hμc⟩ := hcut
    rw [hμc] at h1
    exact hnone h1.symm

/-- The selected packet column already controls every term of a literal
subtree, including the part on the preceding collar. Outside the subtree
the raw jet vanishes. Source: 03-separation.tex:149–172 and 04-calculus.tex:95–109. -/
private theorem preparedSubtreeColumn {C Q : PacketCore Tag F n b}
    (M : PreparedPacketEvaluationMap C Q) (p : Fin m) (π : Space p.val)
    {R W : PacketRequest m n k b}
    (hW : (M.prepare (tailRequested p π R)).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E)
    (B' : DifferentiatedPacketBounds
      (A.weaken (PacketRequest.overlay_refines_right
        ((M.refines (tailRequested p π R)).trans hW)) rfl)
      (fun i => preparedOverlayEvaluation M.prepare M.refines M.evaluateOn hW (E i)))
    (hB' : PreparedBoundsOutput B B')
    (i : ι) (u : ℝ) (safe : SafeColumn (E i) B.threshold B.constant u) :
    TailColumnBound (preparedSubtreeEval M p π hW (E i))
      ⟨B.threshold.comparisons ++ B'.threshold.comparisons⟩ (max B.constant B'.constant) u := by
  intro sign j α word hw z hz point
  have hr' : B'.threshold.Ready (A.test i).path z.re :=
    fun e he => hz.1.2.2 e (List.mem_append_right _ he)
  have hscale := (scale_re_positive (A.test i).geometry le_rfl
    ((A.test i).ownerRegion_onTail_subset (preparedSubtreeEval M p π hW (E i)).room sign j .band hz.1.1).1).le
  by_cases hpre : UnderPrefix p π ⟨j.castSucc, α⟩
  · have hjet : ((preparedSubtreeEval M p π hW (E i)).raw sign ⟨j.castSucc, α⟩).jet =
        ((M.evaluateOverlay hW (E i)).raw sign ⟨j.castSucc, α⟩).jet :=
      preparedTailRaw_jet_prefix M p π hW (E i) sign ⟨j.castSucc, α⟩ hpre
    rw [hjet]
    have sub := subtree_owner (A.test i) (preparedSubtreeEval M p π hW (E i)).room
        ((M.refines (tailRequested p π R)).trans hW)
    have point' : ColumnPoint ((A.test i).weaken (PacketRequest.overlay_refines_right
        ((M.refines (tailRequested p π R)).trans hW))) u sign j z := by
      rcases point with he | ⟨hj, exc, hc, win⟩
      · exact Or.inl he
      · exact Or.inr ⟨hj, exc, overlay_owner (A.test i) ((M.refines (tailRequested p π R)).trans hW) sign _ .collar hc, win⟩
    exact (columnPoint_raw (hB'.safe_columns i u safe) sign j α word hw
      (sub sign j .band hz.1.1)
      ⟨(subtree_start M hW _).trans hz.1.2.1, hr'⟩ (PacketTest.mainDemandAt_mono sub hz.2) point').trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hscale)
  · have hjet : ((preparedSubtreeEval M p π hW (E i)).raw sign ⟨j.castSucc, α⟩).jet =
        fun _ _ => 0 :=
      preparedTailRaw_jet_outside M p π hW (E i) sign ⟨j.castSucc, α⟩ hpre
    rw [hjet, logPlusNorm_zero]
    exact mul_nonneg (lt_max_of_lt_left B.constant_positive).le hscale

private def preparedSubtreeBounds {C Q : PacketCore Tag F n b}
    (M : PreparedPacketEvaluationMap C Q) (p : Fin m) (π : Space p.val)
    {R W : PacketRequest m n k b} (hR : PrefixTailRequest p π R)
    (hW : (M.prepare (tailRequested p π R)).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E)
    (B' : DifferentiatedPacketBounds
      (A.weaken (PacketRequest.overlay_refines_right
        ((M.refines (tailRequested p π R)).trans hW)) rfl)
      (fun i => preparedOverlayEvaluation M.prepare M.refines M.evaluateOn hW (E i)))
    (hB' : PreparedBoundsOutput B B')
    (hlog : Q.logarithm = C.logarithm)
    (κ c : ℝ) (hκ : 0 ≤ κ) (hc : 0 ≤ c)
    (hcut : ∀ eta cLoss : ℝ, 0 ≤ eta → 0 ≤ cLoss →
      ∀ i sign (j : Fin m) z cost,
        z ∈ ((A.test i).geometry.room sign j).domain →
        B.LossControlledAt eta cLoss i sign j z cost →
        B'.LossControlledAt (κ * eta) (κ * cLoss + c) i sign j z cost)
    (hjoin : ∀ eta cLoss : ℝ, 0 ≤ eta → 0 ≤ cLoss → ∀ i (j : Fin m) z,
      JoinFactorsBoundedAt A E i j z (eta * (A.test i).path.joinCost j z.re + cLoss) →
      JoinFactorsBoundedAt
        (A.weaken (PacketRequest.overlay_refines_right
          ((M.refines (tailRequested p π R)).trans hW)) rfl)
        (fun i => preparedOverlayEvaluation M.prepare M.refines M.evaluateOn hW (E i)) i j z
        ((κ * eta) * (A.test i).path.joinCost j z.re + (κ * cLoss + c))) :
    TailBoundsOn (tailRequested p π R) (restrictedPacketAtlas Q p π) A E B
      (fun i => preparedSubtreeEval M p π hW (E i)) where
  constant := max B.constant B'.constant
  constant_positive := lt_max_of_lt_left B.constant_positive
  threshold := { comparisons := B.threshold.comparisons ++ B'.threshold.comparisons }
  threshold_expressions := by
    intro e he
    rcases List.mem_append.mp he with heB | heB'
    · exact B.threshold_expressions e heB
    · exact B'.threshold_expressions e heB'
  threshold_base := fun _ he => List.mem_append_left _ he
  cap_control := by
    intro i j k hij hjk leading free ε hε
    obtain ⟨U, hU⟩ := A.cap_control i j k hij hjk leading free ε hε
    exact ⟨U, fun q u hu hs => hU q u hu ((subtree_start M hW _).trans hs)⟩
  coverage := by
    intro i sign α z ht used
    change z ∈ preparedTailDomain (M.evaluateOverlay hW (E i)) p π sign α
    by_cases hpre : UnderPrefix p π α
    · rw [preparedTailDomain_prefix _ _ _ _ _ hpre]
      exact (B'.coverage i z ⟨(subtree_start M hW _).trans ht.1,
        fun e he => ht.2 e (List.mem_append_right _ he)⟩).1 sign α
          (PacketTest.mainDemandAt_mono (overlay_owner (A.test i) ((M.refines (tailRequested p π R)).trans hW)) used)
    · rw [preparedTailDomain_outside _ _ _ _ _ hpre]
      trivial
  growth := by
    intro i sign j α word hw z hz
    have hr' : B'.threshold.Ready (A.test i).path z.re :=
      fun e he => hz.1.2.2 e (List.mem_append_right _ he)
    have hzdom : z ∈ ((A.test i).geometry.room sign j).domain :=
      ((A.test i).ownerRegion_onTail_subset (preparedSubtreeEval M p π hW (E i)).room sign j .band hz.1.1).1
    have hscale := (scale_re_positive (A.test i).geometry le_rfl hzdom).le
    have hexc := enteringExceptional_nonnegative (A.test i).path j
    have hK_pos : 0 ≤ max B.constant B'.constant :=
      (lt_max_of_lt_left B.constant_positive).le
    by_cases hpre : UnderPrefix p π ⟨j.castSucc, α⟩
    · have hjet : ((preparedSubtreeEval M p π hW (E i)).raw sign ⟨j.castSucc, α⟩).jet =
          ((M.evaluateOverlay hW (E i)).raw sign ⟨j.castSucc, α⟩).jet :=
        preparedTailRaw_jet_prefix M p π hW (E i) sign ⟨j.castSucc, α⟩ hpre
      rw [hjet]
      have sub := subtree_owner (A.test i) (preparedSubtreeEval M p π hW (E i)).room
        ((M.refines (tailRequested p π R)).trans hW)
      have hg := B'.raw_growth i sign j α word hw z
        ⟨⟨sub sign j .band hz.1.1, (subtree_start M hW _).trans hz.1.2.1, hr'⟩,
          PacketTest.mainDemandAt_mono sub hz.2⟩
      exact hg.trans (add_le_add
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hscale)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hexc))
    · have hjet : ((preparedSubtreeEval M p π hW (E i)).raw sign ⟨j.castSucc, α⟩).jet =
          fun _ _ => 0 :=
        preparedTailRaw_jet_outside M p π hW (E i) sign ⟨j.castSucc, α⟩ hpre
      rw [hjet, logPlusNorm_zero]
      exact add_nonneg (mul_nonneg hK_pos hscale) (mul_nonneg hK_pos hexc)
  side_growth := by
    intro i sign j α word hw z hz used
    have hr' : B'.threshold.Ready (A.test i).path z.re :=
      fun e he => hz.2.2 e (List.mem_append_right _ he)
    have hzdom : z ∈ ((A.test i).geometry.room sign j).domain :=
      ((A.test i).ownerRegion_onTail_subset (preparedSubtreeEval M p π hW (E i)).room sign j .fringe hz.1).1
    have hscale := (scale_re_positive (A.test i).geometry le_rfl hzdom).le
    have hK_pos : 0 ≤ max B.constant B'.constant :=
      (lt_max_of_lt_left B.constant_positive).le
    by_cases hpre : UnderPrefix p π ⟨j.castSucc, α⟩
    · have hjet : ((preparedSubtreeEval M p π hW (E i)).raw sign ⟨j.castSucc, α⟩).jet =
          ((M.evaluateOverlay hW (E i)).raw sign ⟨j.castSucc, α⟩).jet :=
        preparedTailRaw_jet_prefix M p π hW (E i) sign ⟨j.castSucc, α⟩ hpre
      rw [hjet]
      have sub := subtree_owner (A.test i) (preparedSubtreeEval M p π hW (E i)).room
        ((M.refines (tailRequested p π R)).trans hW)
      have hg := B'.side_growth i sign j α word hw z
        ⟨sub sign j .fringe hz.1, (subtree_start M hW _).trans hz.2.1, hr'⟩
        (PacketTest.mainDemandAt_mono (overlay_owner (A.test i) ((M.refines (tailRequested p π R)).trans hW)) used)
      exact hg.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hscale)
    · have hjet : ((preparedSubtreeEval M p π hW (E i)).raw sign ⟨j.castSucc, α⟩).jet =
          fun _ _ => 0 :=
        preparedTailRaw_jet_outside M p π hW (E i) sign ⟨j.castSucc, α⟩ hpre
      rw [hjet, logPlusNorm_zero]
      exact mul_nonneg hK_pos hscale
  safe_columns := preparedSubtreeColumn M p π hW A E B B' hB'
  sourceCount := B'.sourceCount
  sourcePrecision := min B.sourcePrecision B'.sourcePrecision
  sourcePrecision_positive := lt_min B.sourcePrecision_positive B'.sourcePrecision_positive
  sources := preparedSubtreeSources M p π hW A E B B' hB'
  source_count := by
    intro i sign j α hα word hw direction
    by_cases hpre : UnderPrefix p π ⟨j.castSucc, α⟩
    · rw [preparedSubtreeSources_of_under M p π hW A E B B' hB' i sign j α hα word hw direction hpre]
      exact B'.source_count i sign j (.raw sign ⟨j.castSucc, α⟩)
        (Or.inl ⟨α, rfl, hα⟩) word hw direction
    · rw [preparedSubtreeSources_of_not_under M p π hW A E B B' hB' i sign j α hα word hw direction hpre]
      exact Nat.zero_le _
  source_precision := by
    intro i sign j α hα word hw direction
    by_cases hpre : UnderPrefix p π ⟨j.castSucc, α⟩
    · rw [preparedSubtreeSources_of_under M p π hW A E B B' hB' i sign j α hα word hw direction hpre]
      intro q
      exact pulledBackPacketSource_precision hB' _
    · rw [preparedSubtreeSources_of_not_under M p π hW A E B B' hB' i sign j α hα word hw direction hpre]
      intro q
      exact Fin.elim0 q
  source_prefactor := by
    intro i sign j α hα word hw direction
    by_cases hpre : UnderPrefix p π ⟨j.castSucc, α⟩
    · rw [preparedSubtreeSources_of_under M p π hW A E B B' hB' i sign j α hα word hw direction hpre]
      intro q
      exact pulledBackPacketSource_prefactor hB' _
    · rw [preparedSubtreeSources_of_not_under M p π hW A E B B' hB' i sign j α hα word hw direction hpre]
      intro q
      exact Fin.elim0 q
  source_cost := by
    intro i sign j α hα word hw direction
    by_cases hpre : UnderPrefix p π ⟨j.castSucc, α⟩
    · rw [preparedSubtreeSources_of_under M p π hW A E B B' hB' i sign j α hα word hw direction hpre]
      intro q
      exact pulledBackPacketSource_costLower hB' _
    · rw [preparedSubtreeSources_of_not_under M p π hW A E B B' hB' i sign j α hα word hw direction hpre]
      intro q
      exact Fin.elim0 q
  lossFactor := κ
  lossFactor_nonnegative := hκ
  lossOffset := c
  lossOffset_nonnegative := hc
  losses := by
    intro eta cLoss hEta hcLoss i sign j z U hz hLC hsc sign' α hα word hw hzd
    have room : z ∈ ((A.test i).geometry.room sign j).domain := hz
    have hLC' := hcut eta cLoss hEta hcLoss i sign j z U room ⟨hLC, hsc⟩
    by_cases hpre : UnderPrefix p π α
    · have hjet : ((preparedSubtreeEval M p π hW (E i)).raw sign' α).jet =
          ((M.evaluateOverlay hW (E i)).raw sign' α).jet :=
        preparedTailRaw_jet_prefix M p π hW (E i) sign' α hpre
      have hdom : (preparedSubtreeEval M p π hW (E i)).domain sign' α =
          (M.evaluateOverlay hW (E i)).domain sign' α :=
        preparedTailDomain_prefix (M.evaluateOverlay hW (E i)) p π sign' α hpre
      rw [hjet]
      have hzd' : z ∈ (M.evaluateOverlay hW (E i)).lossDomain sign' α := by
        unfold TailEvalOn.lossDomain at hzd
        unfold PacketEvaluation.lossDomain
        change z ∈ (if h : α.1.val < m then
          ((A.test i).geometry.room sign' ⟨α.1.val, h⟩).belowSide ∩
            (preparedSubtreeEval M p π hW (E i)).domain sign' α
          else (preparedSubtreeEval M p π hW (E i)).domain sign' α) at hzd
        rw [hdom] at hzd
        split_ifs at hzd ⊢ with h
        · exact ⟨overlay_owner (A.test i) ((M.refines (tailRequested p π R)).trans hW) sign' _ .band hzd.1, hzd.2⟩
        · exact hzd
      simpa only [PreparedPacketEvaluationMap.evaluateOverlay_eq_prepared,
        mul_add, mul_assoc, add_assoc] using hLC'.1.1 sign' α
          (PacketTest.mainLossDemandAt_mono (overlay_owner (A.test i) ((M.refines (tailRequested p π R)).trans hW)) hα) word hw hzd'
    · have hjet : ((preparedSubtreeEval M p π hW (E i)).raw sign' α).jet =
          fun _ _ => 0 :=
        preparedTailRaw_jet_outside M p π hW (E i) sign' α hpre
      rw [hjet, logPlusNorm_zero]
      have hpos : 0 ≤ eta * U + cLoss := by
        have hscale := hsc sign j j le_rfl room
        have h1 : 0 ≤ |(((A.test i).geometry.determination sign j).scale j z).re| := abs_nonneg _
        have h2 : 0 ≤ logPlusNorm (((A.test i).geometry.determination sign j).scale j z) :=
          Real.log_nonneg (le_max_left 1 _)
        linarith
      exact add_nonneg (mul_nonneg hκ hpos) hc
  join_losses := by
    intro eta cLoss hEta hcLoss i j z hJC sign l α hjl hα word hw hz hzd
    have hJC' := hjoin eta cLoss hEta hcLoss i j z hJC
    by_cases hpre : UnderPrefix p π ⟨l.castSucc, α⟩
    · have hjet : ((preparedSubtreeEval M p π hW (E i)).raw sign ⟨l.castSucc, α⟩).jet =
          ((M.evaluateOverlay hW (E i)).raw sign ⟨l.castSucc, α⟩).jet :=
        preparedTailRaw_jet_prefix M p π hW (E i) sign ⟨l.castSucc, α⟩ hpre
      have hdom : (preparedSubtreeEval M p π hW (E i)).domain sign ⟨l.castSucc, α⟩ =
          (M.evaluateOverlay hW (E i)).domain sign ⟨l.castSucc, α⟩ :=
        preparedTailDomain_prefix (M.evaluateOverlay hW (E i)) p π sign ⟨l.castSucc, α⟩ hpre
      rw [hjet]
      rw [hdom] at hzd
      simpa only [PreparedPacketEvaluationMap.evaluateOverlay_eq_prepared,
        mul_add, mul_assoc, add_assoc] using hJC'.1 sign l α hjl
          (PacketTest.mainDemandAt_mono (overlay_owner (A.test i) ((M.refines (tailRequested p π R)).trans hW)) hα) word hw (by rw [preparedSubtree_room M hW]; exact hz) hzd
    · have hjet : ((preparedSubtreeEval M p π hW (E i)).raw sign ⟨l.castSucc, α⟩).jet =
          fun _ _ => 0 :=
        preparedTailRaw_jet_outside M p π hW (E i) sign ⟨l.castSucc, α⟩ hpre
      rw [hjet, logPlusNorm_zero]
      have hpos : 0 ≤ eta * (A.test i).path.joinCost j z.re + cLoss := by
        have hscale := hJC.2.2.2 sign l l hjl le_rfl hz
        have h1 : 0 ≤ |(((A.test i).geometry.determination sign l).scale l z).re| := abs_nonneg _
        have h2 : 0 ≤ logPlusNorm (((A.test i).geometry.determination sign l).scale l z) :=
          Real.log_nonneg (le_max_left 1 _)
        linarith
      exact add_nonneg (mul_nonneg hκ hpos) hc
  transitionThreshold := B'.threshold
  transitionThreshold_expressions := B'.threshold_expressions
  transitionConstant := B'.constant
  transition := fun t ht => preparedSubtree_transition M p π hR hW A E B' hlog t ht

/-- The prepared map preserves its evaluated domains when the test keeps
its backstep and forgets other demands. Source: 03-separation.tex:91–112,
04-calculus.tex:93–109,245–313. -/
def PreparedDomainsStable {C Q : PacketCore Tag F n b} (M : PreparedPacketEvaluationMap C Q) : Prop :=
  ∀ {S W W' : PacketRequest m n k b}
    (hW : (M.prepare S).Refines W) (hW' : (M.prepare S).Refines W')
    (h : W.Refines W'), W.backstep = W'.backstep →
    ∀ {T : PacketTest F n b W'} (E : PacketEvaluation C T),
      (M.evaluateOverlay hW (E.weaken h)).domain = (M.evaluateOverlay hW' E).domain

theorem identityDomainsStable (C : PacketCore Tag F n b) :
    PreparedDomainsStable (PreparedPacketEvaluationMap.identity C) := by
  intro S W W' hW hW' h hB T E
  rfl

/-- At fixed backstep, the subtree inherits the domain law of the prepared map. Source: 04-calculus.tex:93–109,101–127,245–313. -/
theorem preparedSubtreeEval_weaken {C Q : PacketCore Tag F n b}
    (M : PreparedPacketEvaluationMap C Q)
    (stable : PreparedDomainsStable M) (p : Fin m) (π : Space p.val)
    {S W W' : PacketRequest m n k b} (hW : (M.prepare S).Refines W) (hW' : (M.prepare S).Refines W')
    (h : W.Refines W') (hB : W.backstep = W'.backstep) {T : PacketTest F n b W'} (E : PacketEvaluation C T) :
    (preparedSubtreeEval M p π hW (E.weaken h)).domain =
      (preparedSubtreeEval M p π hW' E).domain := by
  funext sign α
  show preparedTailDomain (M.evaluateOverlay hW (E.weaken h)) p π sign α =
    preparedTailDomain (M.evaluateOverlay hW' E) p π sign α
  by_cases hpre : UnderPrefix p π α
  · rw [preparedTailDomain_prefix (M.evaluateOverlay hW (E.weaken h)) p π sign α hpre,
      preparedTailDomain_prefix (M.evaluateOverlay hW' E) p π sign α hpre]
    exact congrFun (congrFun (stable hW hW' h hB E) sign) α
  · rw [preparedTailDomain_outside (M.evaluateOverlay hW (E.weaken h)) p π sign α hpre,
      preparedTailDomain_outside (M.evaluateOverlay hW' E) p π sign α hpre]

/-- The literal restricted subtree tail of the prepared packet, retaining
its actual preparation, evaluations and full bounds.
Source: 04-calculus.tex:101–127,245–313,356–402. -/
def preparedSubtreeTailCoreOf (C : PacketCore Tag F n b) (D : PacketData C)
    {Q : PacketCore Tag F n b} (M : PreparedPacketEvaluationMap C Q)
    (stable : PreparedDomainsStable M) (p : Fin m)
    (hp : 0 < p.val) (π : Space p.val)
    (hguard : ∀ R : PacketRequest m n k b, TailUsesGuarded R → TailUsesGuarded (M.prepare R))
    (hformula : ∀ sign α, UnderPrefix p π α → α.1.val ≠ m →
      ∃ f : PacketFormula C, LocalPacketFormula C (Q.raw sign α) f)
    (hlog : Q.logarithm = C.logarithm) (hbounds : LinearLossTransport M)
    (hmono : ∀ R R' : PacketRequest m n k b, R.Refines R' → (M.prepare R).Refines (M.prepare R'))
    (hfits : ∃ X : ItemDomainLists m n b, ∀ R R' : PacketRequest m n k b, R.Refines R' →
      DemandItemFits C X R R' (M.prepare (tailRequested p π R)) (M.prepare (tailRequested p π R')))
    (hfloor : ∃ Lst : List (Set (ComplexSpace n)), (∀ U ∈ Lst, U ∈ nhds (fun j => (b j : ℂ))) ∧
      (∀ U ∈ Lst, IsOpen U) ∧
      ∀ E : PacketRequest m n k b, E.ItemFree (PacketRequest.rootPair p π) →
        DemandFloor C Lst E (M.prepare (tailRequested p π E)))
    {g : Bool → LiftedFunction Tag (n + k)} (hg : ∀ sign, Q.raw sign ⟨p.castSucc, π⟩ = g sign) :
    PacketTailCore C D p π g :=
  {
    atlas := restrictedPacketAtlas Q p π
    root_eq := fun sign => by
      change restrictedRaw Q.toPacketAtlas p π sign ⟨p.castSucc, π⟩ = g sign
      rw [restrictedRaw_of_under (Bg := Q.toPacketAtlas) (underPrefix_root p π), hg sign]
    prefix_support := fun sign ν hne j hj => by
      by_contra hnc
      apply hne
      change (restrictedArray Q.toPacketAtlas p π sign).coeff ν = 0
      rw [restrictedArray_coeff]
      rw [ite_eq_right]
      intro hall
      exact hnc (hall j hj)
    formula := restrictedPacketAtlas_formula C p π hformula
    demand := fun R _ => M.prepare (tailRequested p π R)
    demand_refines := fun R _ => M.refines (tailRequested p π R)
    demand_guarded := fun R _ hG => hguard (tailRequested p π R) hG
    demand_loose := fun R _ => RequestControlsLoose.of_controlsSame
      ((M.controlsSame (tailRequested p π R)).trans
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    demand_raiseSideWeight := fun R _ W => M.prepare_raiseSideWeight (tailRequested p π R) W
    demand_transitions := fun L R _ _ =>
      M.prepare_transitions (tailRequested p π L) (tailRequested p π R)
    demand_growthExtension := fun L R _ _ hExt =>
      M.prepare_growthExtension _ _ (tailRequested_growthExtension hExt)
    demand_mono := fun _ _ _ _ h => hmono _ _ (tailRequested_mono p π h)
    demand_itemFits := hfits.elim fun X hX => ⟨X, fun L R _ _ h => hX L R h⟩
    demand_floor := hfloor.elim fun Lst h => ⟨Lst, h.1, h.2.1, fun E _ hE => h.2.2 E hE⟩
    evaluate := fun R _ W hW _ E => preparedSubtreeEval M p π hW E
    evaluate_weaken := fun _ _ _ _ hW hW' h hB _ E =>
      preparedSubtreeEval_weaken M stable p π hW hW' h hB E
    demand_sameShape := fun _ _ _ _ h => (M.growthControlInvariant _ _ (tailRequested_sameShape p π h)).2
    growth_sameShape := fun L L' h K => by
      simp only [(M.growthControlInvariant _ _ (tailRequested_sameShape p π h)).1 K]
    growth := fun L K => |M.growthTransport (tailRequested p π L) K|
    growth_raiseSideWeight := fun L W K =>
      congrArg abs (M.growthTransport_raiseSideWeight (tailRequested p π L) W K)
    growthOfBase := fun R _ W hW _ A E L _ K hLR hK =>
      preparedSubtree_growthOfBase M p π hW A E K hLR hK
    sideNeed := fun R K => M.sideNeed (tailRequested p π R) K
    sideNeed_raiseSideWeight := fun R W K =>
      M.sideNeed_raiseSideWeight (tailRequested p π R) W K
    bounds := fun R hR _ W hW ι A E B K hK hside => by
      obtain ⟨B', hB'⟩ := hbounds ι (tailRequested p π R) W hW A E K B hK hside
      obtain ⟨κ, c, hκ, hc, hcut, hjoin⟩ := hB'.loss_transport
      exact ⟨preparedSubtreeBounds M p π hR hW A E B B' hB' hlog
        κ c hκ hc hcut hjoin⟩
  }

section

variable (C : PacketCore Tag F n b) (D : PacketData C)
    {Q : PacketCore Tag F n b} (M : PreparedPacketEvaluationMap C Q)
    (stable : PreparedDomainsStable M) (p : Fin m)
    (hp : 0 < p.val) (π : Space p.val)
    (hguard : ∀ R : PacketRequest m n k b, TailUsesGuarded R → TailUsesGuarded (M.prepare R))
    (hformula : ∀ sign α, UnderPrefix p π α → α.1.val ≠ m →
      ∃ f : PacketFormula C, LocalPacketFormula C (Q.raw sign α) f)
    (hlog : Q.logarithm = C.logarithm) (hbounds : LinearLossTransport M)
    (hmono : ∀ R R' : PacketRequest m n k b, R.Refines R' → (M.prepare R).Refines (M.prepare R'))
    (hfits : ∃ X : ItemDomainLists m n b, ∀ R R' : PacketRequest m n k b, R.Refines R' →
      DemandItemFits C X R R' (M.prepare (tailRequested p π R)) (M.prepare (tailRequested p π R')))
    (hfloor : ∃ Lst : List (Set (ComplexSpace n)), (∀ U ∈ Lst, U ∈ nhds (fun j => (b j : ℂ))) ∧
      (∀ U ∈ Lst, IsOpen U) ∧
      ∀ E : PacketRequest m n k b, E.ItemFree (PacketRequest.rootPair p π) →
        DemandFloor C Lst E (M.prepare (tailRequested p π E)))
    {g : Bool → LiftedFunction Tag (n + k)} (hg : ∀ sign, Q.raw sign ⟨p.castSucc, π⟩ = g sign)

/-- The literal subtree tail keeps both derivative orders.
Source: 04-calculus.tex:101–127,245–313. -/
theorem preparedSubtreeTailCoreOf_keepsOrders :
    (preparedSubtreeTailCoreOf C D M stable p hp π hguard hformula hlog hbounds hmono hfits hfloor hg).KeepsOrders :=
  fun R _ => ⟨(M.controlsSame (tailRequested p π R)).jetOrder,
      (M.controlsSame (tailRequested p π R)).taylorOrder⟩

/-- The literal subtree retains exactly the original coefficients with
the given prefix. Source: 04-calculus.tex:101–127,245–313. -/
theorem preparedSubtreeTailCoreOf_coeff (sign : Bool) (ν : Retest.FlagExponent m) :
    ((preparedSubtreeTailCoreOf C D M stable p hp π hguard hformula hlog hbounds hmono hfits hfloor hg).atlas.tree.array sign).coeff ν =
      if ∀ (j : Fin m) (hj : j.val < p.val),
          exponentCoordinates m ν j = π ⟨j.val, hj⟩ then
        (Q.tree.array sign).coeff ν else 0 :=
  restrictedArray_coeff Q.toPacketAtlas p π sign ν

/-- Under the retained prefix the literal tail uses the actual prepared
raw jets. Source: 04-calculus.tex:101–127,245–313,407–452. -/
theorem preparedSubtreeTailCoreOf_jet_under
    {R W : PacketRequest m n k b} (hR : PrefixTailRequest p π R)
    (hW : (M.prepare (tailRequested p π R)).Refines W)
    {T : PacketTest F n b W} (E : PacketEvaluation C T)
    (sign : Bool) (α : PacketLabel m) (hα : UnderPrefix p π α) :
    (((preparedSubtreeTailCoreOf C D M stable p hp π hguard hformula hlog hbounds hmono hfits hfloor hg).evaluate R hR W hW T E).raw sign α).jet =
      ((M.evaluateOverlay hW E).raw sign α).jet :=
  preparedTailRaw_jet_prefix M p π hW E sign α hα

/-- Outside the retained prefix every raw jet of the literal tail is zero.
Source: 04-calculus.tex:101–127,245–313. -/
theorem preparedSubtreeTailCoreOf_jet_outside
    {R W : PacketRequest m n k b} (hR : PrefixTailRequest p π R)
    (hW : (M.prepare (tailRequested p π R)).Refines W)
    {T : PacketTest F n b W} (E : PacketEvaluation C T)
    (sign : Bool) (α : PacketLabel m) (hα : ¬ UnderPrefix p π α) :
    (((preparedSubtreeTailCoreOf C D M stable p hp π hguard hformula hlog hbounds hmono hfits hfloor hg).evaluate R hR W hW T E).raw sign α).jet = fun _ _ => 0 :=
  preparedTailRaw_jet_outside M p π hW E sign α hα

/-- Use the given prepared output bounds and their loss transport for
the literal subtree tail. The same original full bound transformer is used.
Source: 04-calculus.tex:101–127,245–313,407–452. -/
def preparedSubtreeBoundsFromInput
    {R W : PacketRequest m n k b} (hR : PrefixTailRequest p π R)
    (hW : (M.prepare (tailRequested p π R)).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E)
    (B' : DifferentiatedPacketBounds
      (A.weaken (PacketRequest.overlay_refines_right
        ((M.refines (tailRequested p π R)).trans hW)) rfl)
      (fun i => preparedOverlayEvaluation M.prepare M.refines M.evaluateOn hW (E i)))
    (hB' : PreparedBoundsOutput B B')
    (κ c : ℝ) (hκ : 0 ≤ κ) (hc : 0 ≤ c)
    (hcut : ∀ eta cLoss : ℝ, 0 ≤ eta → 0 ≤ cLoss →
      ∀ i sign (j : Fin m) z cost,
        z ∈ ((A.test i).geometry.room sign j).domain →
        B.LossControlledAt eta cLoss i sign j z cost →
        B'.LossControlledAt (κ * eta) (κ * cLoss + c) i sign j z cost)
    (hjoin : ∀ eta cLoss : ℝ, 0 ≤ eta → 0 ≤ cLoss → ∀ i (j : Fin m) z,
      JoinFactorsBoundedAt A E i j z (eta * (A.test i).path.joinCost j z.re + cLoss) →
      JoinFactorsBoundedAt
        (A.weaken (PacketRequest.overlay_refines_right
          ((M.refines (tailRequested p π R)).trans hW)) rfl)
        (fun i => preparedOverlayEvaluation M.prepare M.refines M.evaluateOn hW (E i)) i j z
        ((κ * eta) * (A.test i).path.joinCost j z.re + (κ * cLoss + c))) :
    TailBoundsOn (tailRequested p π R) (preparedSubtreeTailCoreOf C D M stable p hp π hguard hformula hlog hbounds hmono hfits hfloor hg).atlas A E B
      (fun i => (preparedSubtreeTailCoreOf C D M stable p hp π hguard hformula hlog hbounds hmono hfits hfloor hg).evaluate R hR W hW (A.test i) (E i)) :=
  preparedSubtreeBounds M p π hR hW A E B B' hB' hlog κ c hκ hc hcut hjoin

end

/-- The subtree of a packet `Q` with a prepared evaluation map from `C` under the label
`⟨p, π⟩` is a tail of `C`, when the preparation keeps guarded uses, the non-terminal raws of
`Q` under the prefix are local formulas in the atoms of `C`, `Q` keeps the logarithms of `C`,
the same prepared output bounds have a fixed linear transport at every numerical loss level,
and the preparation is monotone.
Source: 04-calculus.tex:101–127,245–313,356–402. -/
theorem preparedSubtreeTail_exists (C : PacketCore Tag F n b) (D : PacketData C)
    {Q : PacketCore Tag F n b} (M : PreparedPacketEvaluationMap C Q)
    (stable : PreparedDomainsStable M) (p : Fin m)
    (hp : 0 < p.val) (π : Space p.val)
    (hguard : ∀ R : PacketRequest m n k b, TailUsesGuarded R → TailUsesGuarded (M.prepare R))
    (hformula : ∀ sign α, UnderPrefix p π α → α.1.val ≠ m →
      ∃ f : PacketFormula C, LocalPacketFormula C (Q.raw sign α) f)
    (hlog : Q.logarithm = C.logarithm) (hbounds : LinearLossTransport M)
    (hmono : ∀ R R' : PacketRequest m n k b, R.Refines R' → (M.prepare R).Refines (M.prepare R'))
    (hfits : ∃ X : ItemDomainLists m n b, ∀ R R' : PacketRequest m n k b, R.Refines R' →
      DemandItemFits C X R R' (M.prepare (tailRequested p π R)) (M.prepare (tailRequested p π R')))
    (hfloor : ∃ Lst : List (Set (ComplexSpace n)), (∀ U ∈ Lst, U ∈ nhds (fun j => (b j : ℂ))) ∧
      (∀ U ∈ Lst, IsOpen U) ∧
      ∀ E : PacketRequest m n k b, E.ItemFree (PacketRequest.rootPair p π) →
        DemandFloor C Lst E (M.prepare (tailRequested p π E)))
    {g : Bool → LiftedFunction Tag (n + k)} (hg : ∀ sign, Q.raw sign ⟨p.castSucc, π⟩ = g sign) :
    ∃ T : PacketTailCore C D p π g, T.KeepsOrders := by
  refine ⟨{
    atlas := restrictedPacketAtlas Q p π
    root_eq := fun sign => by
      change restrictedRaw Q.toPacketAtlas p π sign ⟨p.castSucc, π⟩ = g sign
      rw [restrictedRaw_of_under (Bg := Q.toPacketAtlas) (underPrefix_root p π), hg sign]
    prefix_support := fun sign ν hne j hj => by
      by_contra hnc
      apply hne
      change (restrictedArray Q.toPacketAtlas p π sign).coeff ν = 0
      rw [restrictedArray_coeff]
      rw [ite_eq_right]
      intro hall
      exact hnc (hall j hj)
    formula := restrictedPacketAtlas_formula C p π hformula
    demand := fun R _ => M.prepare (tailRequested p π R)
    demand_refines := fun R _ => M.refines (tailRequested p π R)
    demand_guarded := fun R _ hG => hguard (tailRequested p π R) hG
    demand_loose := fun R _ => RequestControlsLoose.of_controlsSame
      ((M.controlsSame (tailRequested p π R)).trans
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    demand_raiseSideWeight := fun R _ W => M.prepare_raiseSideWeight (tailRequested p π R) W
    demand_transitions := fun L R _ _ =>
      M.prepare_transitions (tailRequested p π L) (tailRequested p π R)
    demand_growthExtension := fun L R _ _ hExt =>
      M.prepare_growthExtension _ _ (tailRequested_growthExtension hExt)
    demand_mono := fun _ _ _ _ h => hmono _ _ (tailRequested_mono p π h)
    demand_itemFits := hfits.elim fun X hX => ⟨X, fun L R _ _ h => hX L R h⟩
    demand_floor := hfloor.elim fun Lst h => ⟨Lst, h.1, h.2.1, fun E _ hE => h.2.2 E hE⟩
    evaluate := fun R _ W hW _ E => preparedSubtreeEval M p π hW E
    evaluate_weaken := fun _ _ _ _ hW hW' h hB _ E =>
      preparedSubtreeEval_weaken M stable p π hW hW' h hB E
    demand_sameShape := fun _ _ _ _ h => (M.growthControlInvariant _ _ (tailRequested_sameShape p π h)).2
    growth_sameShape := fun L L' h K => by
      simp only [(M.growthControlInvariant _ _ (tailRequested_sameShape p π h)).1 K]
    growth := fun L K => |M.growthTransport (tailRequested p π L) K|
    growth_raiseSideWeight := fun L W K =>
      congrArg abs (M.growthTransport_raiseSideWeight (tailRequested p π L) W K)
    growthOfBase := fun R _ W hW _ A E L _ K hLR hK =>
      preparedSubtree_growthOfBase M p π hW A E K hLR hK
    sideNeed := fun R K => M.sideNeed (tailRequested p π R) K
    sideNeed_raiseSideWeight := fun R W K =>
      M.sideNeed_raiseSideWeight (tailRequested p π R) W K
    bounds := fun R hR _ W hW ι A E B K hK hside => by
      obtain ⟨B', hB'⟩ := hbounds ι (tailRequested p π R) W hW A E K B hK hside
      obtain ⟨κ, c, hκ, hc, hcut, hjoin⟩ := hB'.loss_transport
      exact ⟨preparedSubtreeBounds M p π hR hW A E B B' hB' hlog
        κ c hκ hc hcut hjoin⟩
  }, fun R _ => ⟨(M.controlsSame (tailRequested p π R)).jetOrder,
      (M.controlsSame (tailRequested p π R)).taylorOrder⟩⟩

end Hilbert16.OwningSymbols
