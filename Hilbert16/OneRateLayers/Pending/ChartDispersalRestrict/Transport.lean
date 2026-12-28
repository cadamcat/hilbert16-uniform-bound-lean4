import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersal
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.OrdinaryPreimageOpen
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.FiniteChildIsolation.PieceFormula
/-!
# Restricting a chart raw jet to a smaller chart extension

A chart raw jet over a chart extension `E` restricts to every chart extension `E'` inside `E`
and every open free domain inside its own that contains a tail of the free reference inputs: the
raw atlas and the cutoffs are kept literally. The packet cores of the two raw jets differ only in
their chart logarithms and background packets, and the functions over `E'` are those over `E`
restricted to the ordinary preimage of `E'.domain`, where they agree
(`FlagChartExtension.Inside`). So evaluations, formula evaluations, source terms and the
differentiated packet bounds move between the two cores along tests whose rooms lie in the
ordinary chart preimage of `E'.domain`, with the same jets.

Source: `04-calculus.tex:90–158`; `03-separation.tex:62–205`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/-- The data restricting a chart raw jet over `E` to a chart extension `E'` inside `E`: an open
free domain inside its own containing a tail of the free reference inputs. -/
structure FlagRawJet.ChartShrink (J : FlagRawJet A word array E) (E' : FlagChartExtension C) where
  inside : E'.Inside E
  free : Set (Space k)
  free_open : IsOpen free
  free_subset : free ⊆ J.freeDomain
  free_reference : ∀ᶠ q in atTop, (fun j => C.reference q (Fin.natAdd n j)) ∈ free

namespace FlagRawJet.ChartShrink

variable {J : FlagRawJet A word array E} {E' : FlagChartExtension C}

theorem realDomain_subset (S : J.ChartShrink E') :
    flagRealDomain E' S.free ⊆ flagRealDomain E J.freeDomain :=
  fun _ hx => ⟨Metric.ball_subset_ball S.inside.1 hx.1, S.free_subset hx.2⟩

/-- The restricted raw jet: the same raw atlas and cutoffs over `E'` and the smaller free
domain. -/
def jet (S : J.ChartShrink E') : FlagRawJet A word array E' where
  toPacketAtlas := J.toPacketAtlas
  tree_array := J.tree_array
  freeDomain := S.free
  freeDomain_open := S.free_open
  freeDomain_inside := S.free_subset.trans J.freeDomain_inside
  reference_free := S.free_reference
  realCentral := fun x hx => J.realCentral x (S.realDomain_subset hx)
  realRawRoot := fun sign x hx => J.realRawRoot sign x (S.realDomain_subset hx)
  actual_jet := fun x hx => J.actual_jet x (S.realDomain_subset hx)
  Cutoff := J.Cutoff
  cutoff := J.cutoff
  cutoff_real := J.cutoff_real

/-! ### Chart functions over the two extensions -/

theorem complexOrdinaryPart_input {R : PacketRequest m n k b} (T : PacketTest F n b R) (z : ℂ) :
    complexOrdinaryPart (T.input z) = T.ordinary.value z := by
  funext l
  simp [complexOrdinaryPart, PacketTest.input]

theorem isOpen_chartPreimage {R : PacketRequest m n k b} (T : PacketTest F n b R)
    {U : Set (ComplexSpace n)} (hU : IsOpen U) : IsOpen (chartPreimage T U) := by
  have h : chartPreimage T U = T.ordinary.domain ∩ T.ordinary.value ⁻¹' U := rfl
  rw [h]
  exact T.ordinary.holomorphic.continuousOn.isOpen_inter_preimage T.ordinary.domain_open hU

theorem complexIndependentJet_eqOn {d : ℕ} {f g : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hfg : EqOn f g U) (w : List (ComplexDerivativeSlot d)) :
    EqOn (complexIndependentJet w f) (complexIndependentJet w g) U := by
  induction w with
  | nil => exact hfg
  | cons slot rest ih =>
      intro x hx
      have hev : complexIndependentJet rest f =ᶠ[𝓝 x] complexIndependentJet rest g := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact ih hy
      obtain ⟨j, im⟩ := slot
      change fderiv ℝ (complexIndependentJet rest f) x (Pi.single j (if im then Complex.I else 1)) =
        fderiv ℝ (complexIndependentJet rest g) x (Pi.single j (if im then Complex.I else 1))
      rw [hev.fderiv_eq]

theorem background_value_eq (S : J.ChartShrink E') (l : Fin m) (α : PacketLabel m)
    (r s : FlagLift F) {x : ComplexSpace (n + k)} (hx : complexOrdinaryPart x ∈ E'.domain) :
    (flagBackgroundRaw E' l α).value r x = (flagBackgroundRaw E l α).value s x := by
  change (if α.2 = 0 then E'.background (complexOrdinaryPart x) l else 0) =
    (if α.2 = 0 then E.background (complexOrdinaryPart x) l else 0)
  rw [S.inside.2.2 _ hx]

theorem logarithm_value_eq (S : J.ChartShrink E') (t : FlagLift F) (i : Fin m)
    {x : ComplexSpace (n + k)} (hx : complexOrdinaryPart x ∈ E'.domain) :
    flagLogarithms E' t x i = flagLogarithms E t x i := by
  unfold flagLogarithms
  rw [S.inside.2.2 _ hx]

theorem background_jet_eq (S : J.ChartShrink E') (l : Fin m) (α : PacketLabel m)
    (r s : FlagLift F) (w : List (ComplexDerivativeSlot (n + k))) {x : ComplexSpace (n + k)}
    (hx : complexOrdinaryPart x ∈ E'.domain) :
    complexIndependentJet w ((flagBackgroundRaw E' l α).value r) x =
      complexIndependentJet w ((flagBackgroundRaw E l α).value s) x :=
  complexIndependentJet_eqOn (isOpen_complexOrdinaryPreimage E'.domain_open)
    (fun _ hy => S.background_value_eq l α r s hy) w hx

theorem logarithm_jet_eq (S : J.ChartShrink E') (t : FlagLift F) (i : Fin m)
    (w : List (ComplexDerivativeSlot (n + k))) {x : ComplexSpace (n + k)}
    (hx : complexOrdinaryPart x ∈ E'.domain) :
    complexIndependentJet w (fun y => flagLogarithms E' t y i) x =
      complexIndependentJet w (fun y => flagLogarithms E t y i) x :=
  complexIndependentJet_eqOn (isOpen_complexOrdinaryPreimage E'.domain_open)
    (fun _ hy => S.logarithm_value_eq t i hy) w hx

/-! ### Lifted evaluations of the chart functions -/

variable {D : Set ℂ} {input : ℂ → ComplexSpace (n + k)}

/-- A background evaluation over `E'` is one over `E` with the same jets. -/
def backgroundToOld (S : J.ChartShrink E') (l : Fin m) (α : PacketLabel m)
    (Ev : LiftedEvaluation (flagBackgroundRaw E' l α) D input) :
    LiftedEvaluation (flagBackgroundRaw E l α) D input where
  lift := Ev.lift
  jet := Ev.jet
  locally_represented := by
    intro z hz
    obtain ⟨W, r, hW, hzW, htag, hrep⟩ := Ev.locally_represented z hz
    refine ⟨W, r, hW, hzW, htag, fun w hw => ?_⟩
    obtain ⟨hdom, hjet⟩ := hrep w hw
    refine ⟨S.inside.2.1 hdom, fun word => ?_⟩
    rw [hjet word]
    exact S.background_jet_eq l α r r word hdom

/-- A background evaluation over `E'` re-evaluated by the global formula over `E`. -/
def backgroundToOldGlobal (S : J.ChartShrink E') (l : Fin m) (α : PacketLabel m)
    (Ev : LiftedEvaluation (flagBackgroundRaw E' l α) D input) :
    LiftedEvaluation (flagBackgroundRaw E l α) D input where
  lift := Ev.lift
  jet := fun word z => complexIndependentJet word ((flagBackgroundRaw E l α).value none) (input z)
  locally_represented := by
    intro z hz
    obtain ⟨W, r, hW, hzW, htag, hrep⟩ := Ev.locally_represented z hz
    exact ⟨W, r, hW, hzW, htag, fun w hw => ⟨S.inside.2.1 (hrep w hw).1, fun _ => rfl⟩⟩

/-- The jets of a background evaluation over `E'` are the global jets over `E` on its domain. -/
theorem background_jet_global (S : J.ChartShrink E') (l : Fin m) (α : PacketLabel m)
    (Ev : LiftedEvaluation (flagBackgroundRaw E' l α) D input) {z : ℂ} (hz : z ∈ D)
    (word : List (ComplexDerivativeSlot (n + k))) :
    Ev.jet word z = complexIndependentJet word ((flagBackgroundRaw E l α).value none) (input z) := by
  obtain ⟨W, r, _, hzW, _, hrep⟩ := Ev.locally_represented z hz
  obtain ⟨hdom, hjet⟩ := hrep z ⟨hzW, hz⟩
  rw [hjet word]
  exact S.background_jet_eq l α r none word hdom

/-- A background evaluation over `E`, on a part of its domain whose inputs have ordinary part in
`E'.domain`, is one over `E'` with the same jets. -/
def backgroundToNew (S : J.ChartShrink E') (l : Fin m) (α : PacketLabel m) {D' : Set ℂ}
    (Ev : LiftedEvaluation (flagBackgroundRaw E l α) D input) (hD : D' ⊆ D)
    (hin : ∀ z ∈ D', complexOrdinaryPart (input z) ∈ E'.domain) :
    LiftedEvaluation (flagBackgroundRaw E' l α) D' input where
  lift := Ev.lift
  jet := Ev.jet
  locally_represented := by
    intro z hz
    obtain ⟨W, r, hW, hzW, htag, hrep⟩ := Ev.locally_represented z (hD hz)
    refine ⟨W, r, hW, hzW, htag, fun w hw => ?_⟩
    obtain ⟨_, hjet⟩ := hrep w ⟨hw.1, hD hw.2⟩
    have hdom : complexOrdinaryPart (input w) ∈ E'.domain := hin w hw.2
    refine ⟨hdom, fun word => ?_⟩
    rw [hjet word]
    exact (S.background_jet_eq l α r r word hdom).symm

/-- A logarithm evaluation over `E'` is one over `E` with the same jets. -/
def logarithmToOld (S : J.ChartShrink E') (i : Fin m)
    (Ev : LiftedEvaluation (flagLogarithm E' i) D input) :
    LiftedEvaluation (flagLogarithm E i) D input where
  lift := Ev.lift
  jet := Ev.jet
  locally_represented := by
    intro z hz
    obtain ⟨W, r, hW, hzW, htag, hrep⟩ := Ev.locally_represented z hz
    refine ⟨W, r, hW, hzW, htag, fun w hw => ?_⟩
    obtain ⟨hdom, hjet⟩ := hrep w hw
    refine ⟨⟨hdom.1, S.inside.2.1 hdom.2⟩, fun word => ?_⟩
    rw [hjet word]
    exact S.logarithm_jet_eq r i word hdom.2

/-- A logarithm evaluation over `E` whose inputs have ordinary part in `E'.domain` is one over
`E'` with the same jets. -/
def logarithmToNew (S : J.ChartShrink E') (i : Fin m)
    (Ev : LiftedEvaluation (flagLogarithm E i) D input)
    (hin : ∀ z ∈ D, complexOrdinaryPart (input z) ∈ E'.domain) :
    LiftedEvaluation (flagLogarithm E' i) D input where
  lift := Ev.lift
  jet := Ev.jet
  locally_represented := by
    intro z hz
    obtain ⟨W, r, hW, hzW, htag, hrep⟩ := Ev.locally_represented z hz
    refine ⟨W, r, hW, hzW, htag, fun w hw => ?_⟩
    obtain ⟨hdom, hjet⟩ := hrep w hw
    have hdom' : complexOrdinaryPart (input w) ∈ E'.domain := hin w hw.2
    refine ⟨⟨hdom.1, hdom'⟩, fun word => ?_⟩
    rw [hjet word]
    exact (S.logarithm_jet_eq r i word hdom').symm

/-! ### Evaluations of the two cores -/

variable (S : J.ChartShrink E') (hm : 0 < m)

theorem mem_of_chartPreimage {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {U : Set (ComplexSpace n)} {z : ℂ} (hz : z ∈ chartPreimage T U) :
    complexOrdinaryPart (T.input z) ∈ U := by
  rw [complexOrdinaryPart_input]
  exact hz.2

/-- An evaluation of the restricted core is one of the old core: the same raws, backgrounds,
logarithms and cutoffs with their jets, and the background packets re-evaluated by their global
formulas over `E`. -/
def toOld {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (Ev : PacketEvaluation (S.jet.toCore hm) T) : PacketEvaluation (J.toCore hm) T where
  domain := Ev.domain
  domain_open := Ev.domain_open
  raw := Ev.raw
  coverageThreshold := Ev.coverageThreshold
  coverage_ready := Ev.coverage_ready
  requested_band := Ev.requested_band
  lift := Ev.lift
  root_lifts := Ev.root_lifts
  raw_lift := Ev.raw_lift
  background := fun sign j l => S.backgroundToOld l ⟨j.castSucc, 0⟩ (Ev.background sign j l)
  logarithm := fun sign j l => S.logarithmToOld l (Ev.logarithm sign j l)
  background_lift := Ev.background_lift
  logarithm_lift := Ev.logarithm_lift
  background_identity := Ev.background_identity
  logarithm_identity := Ev.logarithm_identity
  backgroundRawDomain := Ev.backgroundRawDomain
  backgroundRawDomain_open := Ev.backgroundRawDomain_open
  backgroundRaw := fun l sign α => S.backgroundToOldGlobal l α (Ev.backgroundRaw l sign α)
  backgroundRaw_lift := Ev.backgroundRaw_lift
  terminalLift := Ev.terminalLift
  raw_terminal_lift := Ev.raw_terminal_lift
  backgroundRaw_terminal_lift := Ev.backgroundRaw_terminal_lift
  background_zero_prefix := Ev.background_zero_prefix
  background_zero_value := by
    intro l sign j w z hz
    change complexIndependentJet w ((flagBackgroundRaw E l ⟨j.castSucc, 0⟩).value none)
      (T.input z) = (Ev.background sign j l).jet w z
    rw [← S.background_jet_global l _ (Ev.backgroundRaw l sign ⟨j.castSucc, 0⟩)
      (Ev.background_zero_prefix l sign j hz) w]
    exact Ev.background_zero_value l sign j w z hz
  requested_domains := Ev.requested_domains
  cutoffDomain := Ev.cutoffDomain
  cutoff := Ev.cutoff

/-- Retained determinations of the restricted core are those of the old core. -/
def flagToOld {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (Ev : PacketFlagEvaluation (S.jet.toCore hm) T) : PacketFlagEvaluation (J.toCore hm) T where
  lift := Ev.lift
  root_lifts := Ev.root_lifts
  background := fun sign j l => S.backgroundToOld l ⟨j.castSucc, 0⟩ (Ev.background sign j l)
  logarithm := fun sign j l => S.logarithmToOld l (Ev.logarithm sign j l)
  background_lift := Ev.background_lift
  logarithm_lift := Ev.logarithm_lift
  background_identity := Ev.background_identity
  logarithm_identity := Ev.logarithm_identity
  cutoffDomain := Ev.cutoffDomain
  cutoff := Ev.cutoff

/-- An evaluation of the old core along a test whose rooms lie in the ordinary chart preimage of
`E'.domain` is one of the restricted core: the same jets, with the background-packet domains cut
down to that preimage. -/
def toNew {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (Ev : PacketEvaluation (J.toCore hm) T)
    (hroom : ∀ sign j, (T.geometry.room sign j).domain ⊆ chartPreimage T E'.domain) :
    PacketEvaluation (S.jet.toCore hm) T where
  domain := Ev.domain
  domain_open := Ev.domain_open
  raw := Ev.raw
  coverageThreshold := Ev.coverageThreshold
  coverage_ready := Ev.coverage_ready
  requested_band := Ev.requested_band
  lift := Ev.lift
  root_lifts := Ev.root_lifts
  raw_lift := Ev.raw_lift
  background := fun sign j l => S.backgroundToNew l ⟨j.castSucc, 0⟩ (Ev.background sign j l)
    subset_rfl (fun _ hz => mem_of_chartPreimage (hroom sign j hz))
  logarithm := fun sign j l => S.logarithmToNew l (Ev.logarithm sign j l)
    (fun _ hz => mem_of_chartPreimage (hroom sign j hz))
  background_lift := Ev.background_lift
  logarithm_lift := Ev.logarithm_lift
  background_identity := Ev.background_identity
  logarithm_identity := Ev.logarithm_identity
  backgroundRawDomain := fun l sign α => Ev.backgroundRawDomain l sign α ∩ chartPreimage T E'.domain
  backgroundRawDomain_open := fun l sign α =>
    (Ev.backgroundRawDomain_open l sign α).inter (isOpen_chartPreimage T E'.domain_open)
  backgroundRaw := fun l sign α => S.backgroundToNew l α (Ev.backgroundRaw l sign α)
    inter_subset_left (fun _ hz => mem_of_chartPreimage hz.2)
  backgroundRaw_lift := Ev.backgroundRaw_lift
  terminalLift := Ev.terminalLift
  raw_terminal_lift := Ev.raw_terminal_lift
  backgroundRaw_terminal_lift := Ev.backgroundRaw_terminal_lift
  background_zero_prefix := fun l sign j =>
    subset_inter (Ev.background_zero_prefix l sign j) (hroom sign j)
  background_zero_value := Ev.background_zero_value
  requested_domains := by
    intro u hu
    have h := Ev.requested_domains u hu
    obtain ⟨sign, label, node, owner, region⟩ := u
    cases node with
    | none => exact h
    | some l =>
      exact fun guard => subset_inter (h guard)
        (fun z hz => hroom sign owner (T.ownerRegion_subset_domain _ _ _ hz.1))
  cutoffDomain := Ev.cutoffDomain
  cutoff := Ev.cutoff

/-- The rooms of a test carrying a flag evaluation of the restricted core lie in the ordinary
chart preimage of `E'.domain`. -/
theorem room_subset_of_flag {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (Ev : PacketFlagEvaluation (S.jet.toCore hm) T) (sign : Bool) (j : Fin m) :
    (T.geometry.room sign j).domain ⊆ chartPreimage T E'.domain := by
  intro z hz
  obtain ⟨W, r, _, hzW, _, hrep⟩ := (Ev.background sign j ⟨0, hm⟩).locally_represented z hz
  have hdom := (hrep z ⟨hzW, hz⟩).1
  change complexOrdinaryPart (T.input z) ∈ E'.domain at hdom
  rw [complexOrdinaryPart_input] at hdom
  exact ⟨(T.room_ordinary_range hz).1, hdom⟩

/-- Chart background evaluations of the restricted core are, after re-evaluation, those of the
old core. -/
theorem chartBackground_toOld {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {Ev : PacketEvaluation (S.jet.toCore hm) T} (h : ChartBackgroundEvaluation S.jet hm Ev) :
    ChartBackgroundEvaluation J hm (S.toOld hm Ev) :=
  ⟨fun sign j _ hz => ⟨(h.1 sign j hz).1, S.inside.2.1 (h.1 sign j hz).2⟩,
    fun _ _ _ _ _ _ => rfl⟩

/-- Chart background evaluations of the old core along tests with rooms in the preimage of
`E'.domain` are those of the restricted core. -/
theorem chartBackground_toNew {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {Ev : PacketEvaluation (J.toCore hm) T}
    (hroom : ∀ sign j, (T.geometry.room sign j).domain ⊆ chartPreimage T E'.domain)
    (h : ChartBackgroundEvaluation J hm Ev) :
    ChartBackgroundEvaluation S.jet hm (S.toNew hm Ev hroom) := by
  refine ⟨hroom, fun l sign α w z hz => ?_⟩
  change (Ev.backgroundRaw l sign α).jet w z = _
  rw [h.2 l sign α w z ⟨hz.1, S.inside.2.1 hz.2⟩]
  exact (S.background_jet_eq l α none none w (mem_of_chartPreimage hz)).symm

/-- Chart rooms of `E'` on rooms in the preimage of `E'.domain` are chart rooms of `E`. -/
theorem chartTestRooms_old (hE : E'.Inside E) {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (hroom : ∀ sign j, (T.geometry.room sign j).domain ⊆ chartPreimage T E'.domain)
    (h : ChartTestRooms E' T) : ChartTestRooms E T := by
  refine ⟨fun sign j z hz l => ?_, h.2.1, h.2.2.1, h.2.2.2⟩
  rw [h.1 sign j z hz l]
  exact congrFun (hE.2.2 _ (hroom sign j hz).2) l

/-! ### Atoms and formulas -/

/-- Atoms of the old core are atoms of the restricted core. -/
def toAtom : PacketAtom (J.toCore hm) → PacketAtom (S.jet.toCore hm)
  | .raw sign α => .raw sign α
  | .backgroundRaw l sign α => .backgroundRaw l sign α
  | .background sign j l => .background sign j l
  | .logarithm sign j l => .logarithm sign j l
  | .cutoff c => .cutoff c

/-- Atoms of the restricted core are atoms of the old core. -/
def ofAtom : PacketAtom (S.jet.toCore hm) → PacketAtom (J.toCore hm)
  | .raw sign α => .raw sign α
  | .backgroundRaw l sign α => .backgroundRaw l sign α
  | .background sign j l => .background sign j l
  | .logarithm sign j l => .logarithm sign j l
  | .cutoff c => .cutoff c

@[simp] theorem ofAtom_toAtom (x : PacketAtom (J.toCore hm)) : S.ofAtom hm (S.toAtom hm x) = x := by
  cases x <;> rfl

@[simp] theorem toAtom_ofAtom (x : PacketAtom (S.jet.toCore hm)) :
    S.toAtom hm (S.ofAtom hm x) = x := by
  cases x <;> rfl

/-- Formulas of the old core are formulas of the restricted core. -/
def toFormula : PacketFormula (J.toCore hm) → PacketFormula (S.jet.toCore hm)
  | .constant c => .constant c
  | .coordinate j => .coordinate j
  | .atom x => .atom (S.toAtom hm x)
  | .add f g => .add (toFormula f) (toFormula g)
  | .mul f g => .mul (toFormula f) (toFormula g)
  | .inv f => .inv (toFormula f)
  | .exp f => .exp (toFormula f)
  | .differentiate slot f => .differentiate slot (toFormula f)

theorem toFormula_atoms (f : PacketFormula (J.toCore hm)) :
    (S.toFormula hm f).atoms = f.atoms.map (S.toAtom hm) := by
  induction f with
  | constant => rfl
  | coordinate => rfl
  | atom x => rfl
  | add f g hf hg => simp [toFormula, PacketFormula.atoms, hf, hg]
  | mul f g hf hg => simp [toFormula, PacketFormula.atoms, hf, hg]
  | inv f hf => simpa [toFormula, PacketFormula.atoms] using hf
  | exp f hf => simpa [toFormula, PacketFormula.atoms] using hf
  | differentiate s f hf => simpa [toFormula, PacketFormula.atoms] using hf

theorem toFormula_eval (v : PacketAtom (S.jet.toCore hm) → ComplexSpace (n + k) → ℂ)
    (f : PacketFormula (J.toCore hm)) :
    (S.toFormula hm f).eval v = f.eval (fun x => v (S.toAtom hm x)) := by
  induction f with
  | constant => rfl
  | coordinate => rfl
  | atom x => rfl
  | add f g hf hg => simp only [toFormula, PacketFormula.eval, hf, hg]
  | mul f g hf hg => simp only [toFormula, PacketFormula.eval, hf, hg]
  | inv f hf => simp only [toFormula, PacketFormula.eval, hf]
  | exp f hf => simp only [toFormula, PacketFormula.eval, hf]
  | differentiate s f hf => simp only [toFormula, PacketFormula.eval, hf]

theorem toFormula_regular (v : PacketAtom (S.jet.toCore hm) → ComplexSpace (n + k) → ℂ)
    (f : PacketFormula (J.toCore hm)) (x : ComplexSpace (n + k)) :
    (S.toFormula hm f).RegularAt v x ↔ f.RegularAt (fun y => v (S.toAtom hm y)) x := by
  induction f generalizing x with
  | constant => rfl
  | coordinate => rfl
  | atom y => rfl
  | add f g hf hg => simp only [toFormula, PacketFormula.RegularAt, hf, hg]
  | mul f g hf hg => simp only [toFormula, PacketFormula.RegularAt, hf, hg]
  | inv f hf => simp only [toFormula, PacketFormula.RegularAt, hf, toFormula_eval]
  | exp f hf => simp only [toFormula, PacketFormula.RegularAt, hf]
  | differentiate s f hf => simp only [toFormula, PacketFormula.RegularAt, hf]

theorem toFormula_sum (fs : List (PacketFormula (J.toCore hm))) :
    S.toFormula hm (PacketFormula.sum fs) = PacketFormula.sum (fs.map (S.toFormula hm)) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change PacketFormula.add (S.toFormula hm f) (S.toFormula hm (PacketFormula.sum fs)) = _
    rw [ih]
    rfl

theorem toFormula_transition (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ) :
    S.toFormula hm (PacketFormula.transition sign j α terms) =
      PacketFormula.transition sign j α terms := by
  change PacketFormula.add _ (PacketFormula.mul _ (S.toFormula hm (PacketFormula.sum _))) = _
  rw [toFormula_sum, List.map_map]
  rfl

theorem toFormula_backgroundTransition (l : Fin m) (sign : Bool) (j : Fin m) (terms : List ℝ) :
    S.toFormula hm (PacketFormula.backgroundTransition l sign j terms) =
      PacketFormula.backgroundTransition l sign j terms := by
  change PacketFormula.add _ (PacketFormula.mul _ (S.toFormula hm (PacketFormula.sum _))) = _
  rw [toFormula_sum, List.map_map]
  rfl

theorem toFormula_backgroundLabelTransition (l : Fin m) (sign : Bool) (j : Fin m)
    (α : Space j.val) (terms : List ℝ) :
    S.toFormula hm (PacketFormula.backgroundLabelTransition l sign j α terms) =
      PacketFormula.backgroundLabelTransition l sign j α terms := by
  change PacketFormula.add _ (PacketFormula.mul _ (S.toFormula hm (PacketFormula.sum _))) = _
  rw [toFormula_sum, List.map_map]
  rfl

theorem toFormula_normalization (sign : Bool) (j : Fin m) (ν : Space m) :
    S.toFormula hm (PacketFormula.normalization sign j ν) =
      PacketFormula.normalization sign j ν := by
  change PacketFormula.exp (S.toFormula hm (PacketFormula.sum _)) = _
  rw [toFormula_sum, List.map_ofFn]
  rfl

/-- A formula evaluation of the old core on a set inside the ordinary chart preimage of
`E'.domain` is one of the restricted core, with the same jets. -/
def toFormulaEvaluation {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {Ev : PacketEvaluation (J.toCore hm) T}
    {hroom : ∀ sign j, (T.geometry.room sign j).domain ⊆ chartPreimage T E'.domain}
    {f : PacketFormula (J.toCore hm)} {U : Set ℂ} (hU : U ⊆ chartPreimage T E'.domain)
    (V : FormulaEvaluation Ev f U) :
    FormulaEvaluation (S.toNew hm Ev hroom) (S.toFormula hm f) U where
  atom_domains := by
    intro x hx
    rw [S.toFormula_atoms] at hx
    obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
    have h := V.atom_domains x' hx'
    cases x' with
    | backgroundRaw l sign α => exact subset_inter h hU
    | raw sign α => exact h
    | background sign j l => exact h
    | logarithm sign j l => exact h
    | cutoff c => exact h
  jet := V.jet
  local_formula := by
    intro z hz
    obtain ⟨W, v, hW, hzW, hatoms, hreg, hjet⟩ := V.local_formula z hz
    refine ⟨W ∩ {x | complexOrdinaryPart x ∈ E'.domain}, fun x => v (S.ofAtom hm x),
      hW.inter (isOpen_complexOrdinaryPreimage E'.domain_open),
      ⟨hzW, mem_of_chartPreimage (hU hz)⟩, ?_, ?_, ?_⟩
    · intro x hx
      rw [S.toFormula_atoms] at hx
      obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
      obtain ⟨r, htag, hdom, heq⟩ := hatoms x' hx'
      cases x' with
      | raw sign α => exact ⟨r, htag, inter_subset_left.trans hdom, heq.mono inter_subset_left⟩
      | cutoff c => exact ⟨r, htag, inter_subset_left.trans hdom, heq.mono inter_subset_left⟩
      | backgroundRaw l sign α =>
        refine ⟨r, htag, fun y hy => hy.2, fun y hy => ?_⟩
        exact (heq hy.1).trans (S.background_value_eq l α r r hy.2).symm
      | background sign j l =>
        refine ⟨r, htag, fun y hy => hy.2, fun y hy => ?_⟩
        exact (heq hy.1).trans (S.background_value_eq l _ r r hy.2).symm
      | logarithm sign j l =>
        refine ⟨r, htag, fun y hy => ⟨(hdom hy.1).1, hy.2⟩, fun y hy => ?_⟩
        exact (heq hy.1).trans (S.logarithm_value_eq r l hy.2).symm
    · intro x hx
      rw [S.toFormula_regular]
      simpa using hreg x hx.1
    · intro w
      rw [S.toFormula_eval]
      simpa using hjet w

/-- Transport a formula evaluation along an equality of formulas. -/
def castFormulaEvaluation {Tag : Type} {Q : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {Ev : PacketEvaluation Q T} {f g : PacketFormula Q} {U : Set ℂ}
    (h : f = g) (V : FormulaEvaluation Ev f U) : FormulaEvaluation Ev g U :=
  h ▸ V

@[simp] theorem castFormulaEvaluation_jet {Tag : Type} {Q : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {Ev : PacketEvaluation Q T}
    {f g : PacketFormula Q} {U : Set ℂ} (h : f = g) (V : FormulaEvaluation Ev f U) :
    (castFormulaEvaluation h V).jet = V.jet := by
  subst h
  rfl

/-! ### Sources and bounds -/

section Sources

variable {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- Source mechanisms of the old core are mechanisms of the restricted core. -/
def toMechanism {j : Fin m} : SourceMechanism (J.toCore hm) j → SourceMechanism (S.jet.toCore hm) j
  | .cutoff c r hr hd hl cos hc => .cutoff c r hr hd hl cos hc
  | .join i hi => .join i hi

theorem toMechanism_joinIndex {j : Fin m} (μ : SourceMechanism (J.toCore hm) j) :
    (S.toMechanism hm μ).joinIndex = μ.joinIndex := by
  cases μ <;> rfl

theorem toMechanism_baseline {j : Fin m} (μ : SourceMechanism (J.toCore hm) j) (sign : Bool) :
    (S.toMechanism hm μ).baseline sign T = μ.baseline sign T := by
  cases μ with
  | cutoff c r hr hd hl cos hc => cases cos <;> rfl
  | join i hi => rfl

theorem toMechanism_region {j : Fin m} (μ : SourceMechanism (J.toCore hm) j)
    (Ev : PacketEvaluation (J.toCore hm) T)
    (hroom : ∀ sign j, (T.geometry.room sign j).domain ⊆ chartPreimage T E'.domain)
    (sign : Bool) : (S.toMechanism hm μ).region (S.toNew hm Ev hroom) sign = μ.region Ev sign := by
  cases μ <;> rfl

theorem toMechanism_eq_cutoff {j : Fin m} {μ : SourceMechanism (J.toCore hm) j}
    {c : (J.toCore hm).Cutoff} {r : Fin m}
    {hr : r < j} {hd : r ∉ Set.range F.freeNode} {hl : ∀ l, l < j → F.coefficient r l = 0}
    {cos : Option (Fin m)} {hc : ∀ l, cos = some l → j ≤ l}
    (h : S.toMechanism hm μ = SourceMechanism.cutoff (C := S.jet.toCore hm) c r hr hd hl cos hc) :
    μ = SourceMechanism.cutoff c r hr hd hl cos hc := by
  cases μ with
  | cutoff c' r' hr' hd' hl' cos' hc' =>
    simp only [toMechanism] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  | join i hi => simp [toMechanism] at h

/-- A source term of the old core is a source term of the restricted core. -/
def toSource {Ev : PacketEvaluation (J.toCore hm) T}
    {hroom : ∀ sign j, (T.geometry.room sign j).domain ⊆ chartPreimage T E'.domain}
    {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (P : PacketSource Ev sign j H) : PacketSource (S.toNew hm Ev hroom) sign j H where
  mechanism := S.toMechanism hm P.mechanism
  value := P.value
  support := by rw [S.toMechanism_region]; exact P.support
  cost := P.cost
  costLower := P.costLower
  costLower_positive := P.costLower_positive
  cost_comparison := by
    intro z hz hready hv
    rw [S.toMechanism_baseline]
    exact P.cost_comparison z hz hready hv
  cost_positive := P.cost_positive
  prefactor := P.prefactor
  prefactor_positive := P.prefactor_positive
  precision := P.precision
  precision_positive := P.precision_positive
  estimate := P.estimate

theorem ofRequested {sign : Bool} {j : Fin m} {x : PacketAtom (S.jet.toCore hm)}
    (h : RequestedSourceObject R sign j x) : RequestedSourceObject R sign j (S.ofAtom hm x) := by
  rcases h with ⟨α, rfl, hα⟩ | ⟨l, rfl⟩ | ⟨l, α, rfl, hα⟩
  · exact Or.inl ⟨α, rfl, hα⟩
  · exact Or.inr (Or.inl ⟨l, rfl⟩)
  · exact Or.inr (Or.inr ⟨l, α, rfl, hα⟩)

theorem liftedDefect_ofAtom (Ev : PacketEvaluation (J.toCore hm) T)
    (hroom : ∀ sign j, (T.geometry.room sign j).domain ⊆ chartPreimage T E'.domain)
    (x : PacketAtom (S.jet.toCore hm))
    (w : List (ComplexDerivativeSlot (n + k))) (dir : DefectDirection (n + k)) :
    liftedDefect (x.evaluation (S.toNew hm Ev hroom)) w dir =
      liftedDefect ((S.ofAtom hm x).evaluation Ev) w dir := by
  cases x <;> rfl

/-- A source decomposition of the old core is one of the restricted core. -/
def toDecomposition {Ev : PacketEvaluation (J.toCore hm) T}
    {hroom : ∀ sign j, (T.geometry.room sign j).domain ⊆ chartPreimage T E'.domain}
    {sign : Bool} {j : Fin m} {x : PacketAtom (S.jet.toCore hm)}
    {w : List (ComplexDerivativeSlot (n + k))} {dir : DefectDirection (n + k)}
    {H : RateThreshold m} (P : SourceDecomposition Ev sign j (S.ofAtom hm x) w dir H) :
    SourceDecomposition (S.toNew hm Ev hroom) sign j x w dir H where
  count := P.count
  source q := S.toSource hm (P.source q)
  atom_domain := by
    have h := P.atom_domain
    cases x with
    | backgroundRaw l sign' α => exact subset_inter h (fun _ hz => hroom sign j hz.1.1.1)
    | raw sign' α => exact h
    | background sign' j' l => exact h
    | logarithm sign' j' l => exact h
    | cutoff c => exact h
  exact_sum := by
    intro z hz
    rw [S.liftedDefect_ofAtom]
    exact P.exact_sum z (by cases x <;> exact hz)
  root_count := P.root_count

end Sources

section Bounds

variable {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {Ev : ∀ i, PacketEvaluation (J.toCore hm) (A.test i)}
  (hroom : ∀ i sign j, ((A.test i).geometry.room sign j).domain ⊆ chartPreimage (A.test i) E'.domain)

/-- Transition bounds of the old core are transition bounds of the restricted core. -/
def toUniformTransition {t : TransitionRequest m} {H : RateThreshold m} {K : ℝ}
    (U : UniformTransition A Ev t H K) :
    UniformTransition A (fun i => S.toNew hm (Ev i) (hroom i)) t H K where
  truncation := U.truncation
  truncation_terms := U.truncation_terms
  evaluation i := castFormulaEvaluation (S.toFormula_transition hm _ _ _ _)
    (S.toFormulaEvaluation hm (fun _ hz => hroom i _ _ hz.1.1) (U.evaluation i))
  estimate := by
    intro i w hw z hz
    rw [castFormulaEvaluation_jet]
    exact U.estimate i w hw z hz

/-- Uniform bounds of the old core are uniform bounds of the restricted core. -/
def toUniformBounds (B : UniformPacketBounds A Ev) :
    UniformPacketBounds A (fun i => S.toNew hm (Ev i) (hroom i)) where
  constant := B.constant
  constant_positive := B.constant_positive
  threshold := B.threshold
  threshold_expressions := B.threshold_expressions
  coverage := by
    intro i z hw
    have old := B.coverage i z hw
    refine ⟨old.1, ?_⟩
    intro u hu l hb ho hz
    exact ⟨old.2 u hu l hb ho hz, hroom i u.sign u.owner
      ((A.test i).ownerRegion_subset_domain _ _ _ hz)⟩
  comparisons_diverge := B.comparisons_diverge
  raw_growth := B.raw_growth
  side_growth := B.side_growth
  background_raw_growth := B.background_raw_growth
  background_raw_side := B.background_raw_side
  background_jets := B.background_jets
  safe_columns := by
    intro i a h1 h2
    obtain ⟨u, hu, hS⟩ := B.safe_columns i a h1 h2
    exact ⟨u, hu, ⟨hS.growth, hS.entering, hS.background_growth, hS.background_entering⟩⟩
  transition t ht := S.toUniformTransition hm hroom (B.transition t ht)
  joinPrecision := B.joinPrecision
  joinPrecision_positive := B.joinPrecision_positive
  fringePrecision := B.fringePrecision
  fringePrecision_positive := B.fringePrecision_positive
  background_join := B.background_join
  background_fringe := B.background_fringe
  sourceCount := B.sourceCount
  sourcePrecision := B.sourcePrecision
  sourcePrecision_positive := B.sourcePrecision_positive
  sources i sign j x hx w hw dir :=
    S.toDecomposition hm (B.sources i sign j (S.ofAtom hm x) (S.ofRequested hm hx) w hw dir)
  source_count i sign j x hx w hw dir :=
    B.source_count i sign j (S.ofAtom hm x) (S.ofRequested hm hx) w hw dir
  source_precision i sign j x hx w hw dir q :=
    B.source_precision i sign j (S.ofAtom hm x) (S.ofRequested hm hx) w hw dir q
  source_prefactor i sign j x hx w hw dir q :=
    B.source_prefactor i sign j (S.ofAtom hm x) (S.ofRequested hm hx) w hw dir q
  source_cost_lower i sign j x hx w hw dir q :=
    B.source_cost_lower i sign j (S.ofAtom hm x) (S.ofRequested hm hx) w hw dir q

/-- A source index of the copied bounds is a source index of the old bounds. -/
def ofIndex {B : UniformPacketBounds A Ev} (s : PacketSourceIndex (S.toUniformBounds hm hroom B)) :
    PacketSourceIndex B where
  member := s.member
  sign := s.sign
  band := s.band
  atom := S.ofAtom hm s.atom
  requested := S.ofRequested hm s.requested
  word := s.word
  word_requested := s.word_requested
  direction := s.direction
  index := s.index

/-- The active points of a copied source are active for the same old occurrence.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–452. -/
theorem ofIndex_active {B : UniformPacketBounds A Ev}
    (s : PacketSourceIndex (S.toUniformBounds hm hroom B)) :
    s.active ⊆ (S.ofIndex hm hroom s).active := by
  intro z hz
  have sub (a : PacketAtom (S.jet.toCore hm)) :
      (A.test s.member).sourceRegion B.threshold s.sign s.band a ⊆
      (A.test s.member).sourceRegion B.threshold s.sign s.band (S.ofAtom hm a) := by
    cases a <;> exact Set.Subset.rfl
  exact ⟨sub s.atom hz.1, hz.2⟩

theorem ofIndex_joinIndex {B : UniformPacketBounds A Ev}
    (s : PacketSourceIndex (S.toUniformBounds hm hroom B)) :
    s.term.mechanism.joinIndex = (S.ofIndex hm hroom s).term.mechanism.joinIndex :=
  S.toMechanism_joinIndex hm _

/-- Background transitions of the old core are those of the restricted core. -/
def toBackgroundTransition {l : Fin m} {sign : Bool} {j : Fin m} {M : ℝ} {H : RateThreshold m}
    {K : ℝ} (U : UniformBackgroundTransition A Ev l sign j M H K) :
    UniformBackgroundTransition A (fun i => S.toNew hm (Ev i) (hroom i)) l sign j M H K where
  truncation := U.truncation
  truncation_terms := U.truncation_terms
  cutoff_positive := U.cutoff_positive
  evaluation i := castFormulaEvaluation (S.toFormula_backgroundTransition hm _ _ _ _)
    (S.toFormulaEvaluation hm (fun _ hz => hroom i _ _ hz.1.1) (U.evaluation i))
  estimate := by
    intro i w hw z hz
    rw [castFormulaEvaluation_jet]
    exact U.estimate i w hw z hz
  zero_child := U.zero_child

/-- Background label transitions of the old core are those of the restricted core. -/
def toBackgroundLabelTransition {l : Fin m} {sign : Bool} {j : Fin m} {α : Space j.val}
    {M : ℝ} {H : RateThreshold m} {K : ℝ}
    (U : UniformBackgroundLabelTransition A Ev l sign j α M H K) :
    UniformBackgroundLabelTransition A (fun i => S.toNew hm (Ev i) (hroom i)) l sign j α M H K where
  truncation := U.truncation
  truncation_terms := U.truncation_terms
  evaluation i := castFormulaEvaluation (S.toFormula_backgroundLabelTransition hm _ _ _ _ _)
    (S.toFormulaEvaluation hm (fun _ hz => hroom i _ _ hz.1.1) (U.evaluation i))
  estimate := by
    intro i w hw z hz
    rw [castFormulaEvaluation_jet]
    exact U.estimate i w hw z hz

theorem joinFactors_toNew {i : ι} {j : Fin m} {z : ℂ} {V : ℝ}
    (h : JoinFactorsBoundedAt A Ev i j z V) :
    JoinFactorsBoundedAt A (fun i => S.toNew hm (Ev i) (hroom i)) i j z V :=
  ⟨h.1, fun sign l α l' hjl hl w hw hz demand hd => h.2.1 sign l α l' hjl hl w hw hz demand hd.1, h.2.2.1,
    h.2.2.2⟩

/-- Fixed source data retain their normalizations, join weight and reserve under chart restriction. -/
def toFixedSourceLossData (B : UniformPacketBounds A Ev) (D : FixedSourceLossData A Ev B) :
    FixedSourceLossData A (fun i => S.toNew hm (Ev i) (hroom i))
      (S.toUniformBounds hm hroom B) where
  normalization i sign r hr := castFormulaEvaluation (S.toFormula_normalization hm _ _ _)
    (S.toFormulaEvaluation hm (hroom i _ _) (D.normalization i sign r hr))
  joinWeight := D.joinWeight
  joinWeight_nonnegative := D.joinWeight_nonnegative
  joinReserve := D.joinReserve
  joinReserve_positive := D.joinReserve_positive
  joinReserve_lt_one := D.joinReserve_lt_one
  join_precision_room s j hj :=
    D.join_precision_room (S.ofIndex hm hroom s) j ((S.ofIndex_joinIndex hm hroom s).symm.trans hj)

/-- Numerical losses copy at the same level, additive constant and additional threshold. -/
def toNumericalSourceLossBounds {B : UniformPacketBounds A Ev} {D : FixedSourceLossData A Ev B}
    {epsilon K : ℝ} {H : RateThreshold m} (Q : NumericalSourceLossBounds A Ev B D epsilon K H) :
    NumericalSourceLossBounds A (fun i => S.toNew hm (Ev i) (hroom i))
      (S.toUniformBounds hm hroom B) (S.toFixedSourceLossData hm hroom B D) epsilon K H where
  cost_large s z hz hready := Q.cost_large (S.ofIndex hm hroom s) z (S.ofIndex_active hm hroom s hz) hready
  cutoff_raw_loss s hjoin sign α w hw z hz :=
    Q.cutoff_raw_loss (S.ofIndex hm hroom s) ((S.ofIndex_joinIndex hm hroom s).symm.trans hjoin) sign α w hw z (S.ofIndex_active hm hroom s hz)
  cutoff_background_raw_loss s hjoin sign j α l hreq w hw z hz hready demand hd :=
    Q.cutoff_background_raw_loss (S.ofIndex hm hroom s)
      ((S.ofIndex_joinIndex hm hroom s).symm.trans hjoin) sign j α l hreq w hw z (S.ofIndex_active hm hroom s hz) hready demand hd.1
  cutoff_background_loss s hjoin l w hw z hz :=
    Q.cutoff_background_loss (S.ofIndex hm hroom s)
      ((S.ofIndex_joinIndex hm hroom s).symm.trans hjoin) l w hw z (S.ofIndex_active hm hroom s hz)
  cutoff_rule_loss s c r hr hd hl cos hc hrule w hw z hz :=
    Q.cutoff_rule_loss (S.ofIndex hm hroom s) c r hr hd hl cos hc (S.toMechanism_eq_cutoff hm hrule) w hw z (S.ofIndex_active hm hroom s hz)
  cutoff_normalization_loss := by
    intro s hjoin r hr hband w hw z hz hready
    change logPlusNorm ((castFormulaEvaluation _ _).jet w z) ≤ _
    rw [castFormulaEvaluation_jet]
    exact Q.cutoff_normalization_loss (S.ofIndex hm hroom s)
      ((S.ofIndex_joinIndex hm hroom s).symm.trans hjoin) r hr hband w hw z (S.ofIndex_active hm hroom s hz) hready
  cutoff_scale_loss s hjoin sign j l hjl z hz :=
    Q.cutoff_scale_loss (S.ofIndex hm hroom s) ((S.ofIndex_joinIndex hm hroom s).symm.trans hjoin) sign j l hjl z (S.ofIndex_active hm hroom s hz)
  join_normalization_loss := by
    intro s j hj r hr hband w hw z hz hready hcollar
    change logPlusNorm ((castFormulaEvaluation _ _).jet w z) ≤ _
    rw [castFormulaEvaluation_jet]
    exact Q.join_normalization_loss (S.ofIndex hm hroom s) j
      ((S.ofIndex_joinIndex hm hroom s).symm.trans hj) r hr hband w hw z (S.ofIndex_active hm hroom s hz) hready hcollar
  later_join_normalization_loss := by
    intro s j hj r hr hlt w hw z hz hready hdom
    change logPlusNorm ((castFormulaEvaluation _ _).jet w z) ≤ _
    rw [castFormulaEvaluation_jet]
    exact Q.later_join_normalization_loss (S.ofIndex hm hroom s) j
      ((S.ofIndex_joinIndex hm hroom s).symm.trans hj) r hr hlt w hw z (S.ofIndex_active hm hroom s hz) hready hdom
  join_factor_loss s j hj z hz hready :=
    S.joinFactors_toNew hm hroom
      (Q.join_factor_loss (S.ofIndex hm hroom s) j ((S.ofIndex_joinIndex hm hroom s).symm.trans hj)
        z (S.ofIndex_active hm hroom s hz) hready)
/-- The same fixed sources retain every numerical loss tail, including additional readiness. -/
def toSourceLossEvent {B : UniformPacketBounds A Ev} {D : FixedSourceLossData A Ev B}
    (h : FixedSourceLossEvent A Ev B D) :
    FixedSourceLossEvent A (fun i => S.toNew hm (Ev i) (hroom i))
      (S.toUniformBounds hm hroom B) (S.toFixedSourceLossData hm hroom B D) := by
  intro epsilon hepsilon
  obtain ⟨K₀, H₀, hallowed, hlater⟩ := h epsilon hepsilon
  refine ⟨K₀, H₀, hallowed, fun K H hK hH => ?_⟩
  obtain ⟨hK0, hbounds⟩ := hlater K H hK hH
  exact ⟨hK0, fun hbase => S.toNumericalSourceLossBounds hm hroom (hbounds hbase)⟩

/-- Differentiated bounds of the old core are those of the restricted core. -/
def toDifferentiatedBounds (B : DifferentiatedPacketBounds A Ev) :
    DifferentiatedPacketBounds A (fun i => S.toNew hm (Ev i) (hroom i)) where
  toUniformPacketBounds := S.toUniformBounds hm hroom B.toUniformPacketBounds
  fixedSourceLossData := S.toFixedSourceLossData hm hroom B.toUniformPacketBounds B.fixedSourceLossData
  sourceLossEvent := S.toSourceLossEvent hm hroom B.sourceLossEvent
  background_transition l sign j t ht matchAt :=
    S.toBackgroundTransition hm hroom (B.background_transition l sign j t ht matchAt)
  background_label_transition l sign j α t ht hα hreq :=
    S.toBackgroundLabelTransition hm hroom (B.background_label_transition l sign j α t ht hα hreq)
  differentiated_background_join := B.differentiated_background_join

/-- The cross control of the copied bounds is that of the old bounds. -/
theorem crossControl_toNew {B : DifferentiatedPacketBounds A Ev} (h : ChartFrameCrossControl A B) :
    ChartFrameCrossControl A (S.toDifferentiatedBounds hm hroom B) := by
  obtain ⟨⟨ℓe, ce, h1, h2⟩, h3⟩ := h
  refine ⟨⟨ℓe, ce, fun s hs z hz => h1 (S.ofIndex hm hroom s)
      ((S.ofIndex_joinIndex hm hroom s).symm.trans hs) z (S.ofIndex_active hm hroom s hz),
    fun s j₀ hs z hz => h2 (S.ofIndex hm hroom s) j₀
      ((S.ofIndex_joinIndex hm hroom s).symm.trans hs) z (S.ofIndex_active hm hroom s hz)⟩, fun ℓs cs => ?_⟩
  obtain ⟨ℓ, c, h4, h5⟩ := h3 ℓs cs
  refine ⟨ℓ, c, fun i sign j z U hz hready hs he => ?_,
    fun i j₀ z hready hs he => S.joinFactors_toNew hm hroom (h5 i j₀ z hready hs he)⟩
  obtain ⟨g1, g2, g3, g4⟩ := h4 i sign j z U hz hready hs he
  refine ⟨g1, fun sign' j' α l hreq w hw demand hd => g2 sign' j' α l hreq w hw demand hd.1, g3,
    fun r hr hband w hw => ?_⟩
  change logPlusNorm ((castFormulaEvaluation _ _).jet w z) ≤ _
  rw [castFormulaEvaluation_jet]
  exact g4 r hr hband w hw

/-- Safe columns of the old core are safe columns of the restricted core. -/
theorem safeColumn_toNew {i : ι} {H : RateThreshold m} {K u : ℝ} (h : SafeColumn (Ev i) H K u) :
    SafeColumn (S.toNew hm (Ev i) (hroom i)) H K u :=
  ⟨h.growth, h.entering, h.background_growth, h.background_entering⟩

/-- Label growth of the old core is label growth of the restricted core. -/
theorem labelGrowth_toNew {L : PacketRequest m n k b} {K : ℝ} (h : PacketLabelGrowth A Ev L K) :
    PacketLabelGrowth A (fun i => S.toNew hm (Ev i) (hroom i)) L K := by
  obtain ⟨H, hH, hg⟩ := h
  exact ⟨H, hH, ⟨hg.raw_growth, hg.side_growth, hg.background_raw_growth, hg.background_raw_side⟩⟩

end Bounds

/-- Label growth of the re-evaluations in the old core of chart background evaluations of the
restricted core is label growth of these evaluations: the background-packet jets agree on the
rooms. -/
theorem labelGrowth_ofOld {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {Ev : ∀ i, PacketEvaluation (S.jet.toCore hm) (A.test i)}
    (hcb : ∀ i, ChartBackgroundEvaluation S.jet hm (Ev i)) {L : PacketRequest m n k b} {K : ℝ}
    (h : PacketLabelGrowth A (fun i => S.toOld hm (Ev i)) L K) : PacketLabelGrowth A Ev L K := by
  obtain ⟨H, hH, hg⟩ := h
  have hjet : ∀ i l sign (j : Fin m) (α : Space j.val) w z,
      z ∈ ((A.test i).geometry.room sign j).domain →
      ((Ev i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet w z =
        ((S.toOld hm (Ev i)).backgroundRaw l sign ⟨j.castSucc, α⟩).jet w z := by
    intro i l sign j α w z hz
    have hz' := (hcb i).1 sign j hz
    rw [(hcb i).2 l sign _ w z hz']
    exact S.background_jet_eq l _ none none w (mem_of_chartPreimage hz')
  refine ⟨H, hH, ⟨hg.raw_growth, hg.side_growth, fun i sign j α l hreq w hw z hz hready => ?_,
    fun i sign j α l hreq w hw z hz hready => ?_⟩⟩
  · rw [hjet i l sign j α w z (BandRoom.belowSide_subset_domain _ hz)]
    exact hg.background_raw_growth i sign j α l hreq w hw z hz hready
  · rw [hjet i l sign j α w z
      (BandRoom.belowSide_subset_domain _ (BandRoom.fringe_subset_belowSide _ hz))]
    exact hg.background_raw_side i sign j α l hreq w hw z hz hready

end FlagRawJet.ChartShrink

end Hilbert16.OneRateLayers
