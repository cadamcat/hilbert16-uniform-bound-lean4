import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PacketSourceCoverage
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TailBoundsData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LabelGrowthShape
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Pending.TailSourceMultipliers
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.SourceLossOperations
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.EvalSpec
import Hilbert16.IndependentDerivatives.RootPreparation
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeSourceOrigins
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeSupportedSource
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeWindow
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.ColumnPoints
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.FiniteChildIsolation.PieceFormula
import Hilbert16.PacketCalculus.AmbientJetProducts
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.PolyAssembly
import Hilbert16.PacketCalculus.PolyAssemblyBase
import Hilbert16.Retest.JetProduct
/-!
# Fixed source data of the derivative core

Source: 03-separation.tex:91–205; 04-calculus.tex:101–127,245–313,356–402,403–489.
-/

noncomputable section

universe u

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

open Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The fixed sources and normalization data of a derivative output, together
with their original source provenance. No numerical loss level is selected.
Source: 03-separation.tex:174–204; 04-calculus.tex:356–402,407–489. -/
structure DerivFixedSourceOutput {C : PacketCore Tag F n b}
    {R O : PacketRequest m n k b} (hRO : R.Refines O)
    {ι : Type} (A : ControlledPacketTests F b O ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (core : PacketCore Tag F n b) (hcut : core.Cutoff = C.Cutoff)
    (Eout : ∀ i, PacketEvaluation core
      ((A.weaken (PacketRequest.overlay_refines_right hRO) rfl).test i)) where
  uniform : UniformPacketBounds
    (A.weaken (PacketRequest.overlay_refines_right hRO) rfl) Eout
  fixed : FixedSourceLossData
    (A.weaken (PacketRequest.overlay_refines_right hRO) rfl) Eout uniform
  constant_ge : B.constant ≤ uniform.constant
  threshold_mem : ∀ e ∈ B.threshold.comparisons, e ∈ uniform.threshold.comparisons
  joinWeight_eq : fixed.joinWeight = B.joinWeight
  normalization_jet : ∀ i sign r (hr : r ∈ (R.overlay O).normalizations) word z,
    (fixed.normalization i sign r hr).jet word z = (B.normalization i sign r hr).jet word z
  transition_truncation : ∀ t (ht : t ∈ (R.overlay O).transitions),
    (uniform.transition t ht).truncation =
      sourcePrefixTruncation core.tree t.sign t.band t.prefixValues t.budget
  safe_columns : ∀ i u, SafeColumn (E i) B.threshold B.constant u →
    SafeColumn (Eout i) uniform.threshold uniform.constant u
  sources : ∀ s' : PacketSourceIndex uniform,
    s'.term.mechanism.joinIndex = none →
    ∃ s : PacketSourceIndex B.toUniformPacketBounds, s.term.mechanism.joinIndex = none ∧
      s.member = s'.member ∧ s.sign = s'.sign ∧ s.band = s'.band ∧
      s'.active ⊆ s.active ∧ ∀ z ∈ s'.active, s'.term.cost z = s.term.cost z
  source_rules : ∀ (s' : PacketSourceIndex uniform) (c : core.Cutoff),
    (∃ r hr hd hl cos hc, s'.term.mechanism = SourceMechanism.cutoff c r hr hd hl cos hc) →
    ∃ s : PacketSourceIndex B.toUniformPacketBounds,
      (∃ r hr hd hl cos hc, s.term.mechanism =
        SourceMechanism.cutoff (cast hcut c) r hr hd hl cos hc) ∧
      s.member = s'.member ∧ s.sign = s'.sign ∧ s.band = s'.band ∧
      s'.active ⊆ s.active ∧ ∀ z ∈ s'.active, s'.term.cost z = s.term.cost z
  joins : ∀ (s' : PacketSourceIndex uniform) (j : Fin m),
    s'.term.mechanism.joinIndex = some j →
    ∃ s : PacketSourceIndex B.toUniformPacketBounds, s.term.mechanism.joinIndex = some j ∧
      s.member = s'.member ∧ s.sign = s'.sign ∧ s.band = s'.band ∧
      s'.active ⊆ s.active ∧
      B.joinReserve * (s.term.precision * s.term.costLower) ≤
        fixed.joinReserve * (s'.term.precision * s'.term.costLower)

/-- Background labels of a larger request are requested by the smaller one, when
every use of the smaller request is a use of the larger. -/
private theorem requestedBackgroundLabel_of_larger {S W : PacketRequest m n k b}
    (huses : ∀ u ∈ W.domainUses, u ∈ S.domainUses)
    {sign : Bool} {j : Fin m} {α : Space j.val} {l : Fin m}
    (h : RequestedBackgroundLabel W sign j α l) :
    RequestedBackgroundLabel S sign j α l := by
  obtain ⟨u, hu, hs, hb, hl⟩ := h
  exact ⟨u, huses u hu, hs, hb, hl⟩

/-- The output background-raw jets are the packet evaluation's background-raw jets. -/
private theorem derivOutputBackgroundRaw_jet_eq {C : PacketCore Tag F n b} {D : PacketData C}
    (hm : 0 < m) {g : Bool → LiftedFunction Tag (n + k)}
    (T' : PacketTailCore C D ⟨0, hm⟩ 0 g) (core : PacketCore Tag F n b)
    (hcut : core.Cutoff = C.Cutoff)
    (ev : PreparedOverlayEvaluate C core (rootPrepare hm T') (rootPrepare_refines hm T'))
    (hspec : DerivEvaluateSpec hm T' core hcut ev)
    {ι : Type} {R O : PacketRequest m n k b} (hPO : (rootPrepare hm T' R).Refines O)
    (A_base : ControlledPacketTests F b O ι) (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (i : ι) (l : Fin m) (sign : Bool) (α : PacketLabel m)
    (w : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    ((preparedOverlayEvaluation (rootPrepare hm T') (rootPrepare_refines hm T') ev hPO
        (E_base i)).backgroundRaw l sign α).jet w z =
      ((E_base i).backgroundRaw l sign α).jet w z :=
  (hspec.2.2.1 R O hPO (A_base.test i) (E_base i) l sign α).2 w z

/-- The output background jets are the packet evaluation's background jets. -/
private theorem derivOutputBackground_jet_eq {C : PacketCore Tag F n b} {D : PacketData C}
    (hm : 0 < m) {g : Bool → LiftedFunction Tag (n + k)}
    (T' : PacketTailCore C D ⟨0, hm⟩ 0 g) (core : PacketCore Tag F n b)
    (hcut : core.Cutoff = C.Cutoff)
    (ev : PreparedOverlayEvaluate C core (rootPrepare hm T') (rootPrepare_refines hm T'))
    (hspec : DerivEvaluateSpec hm T' core hcut ev)
    {ι : Type} {R O : PacketRequest m n k b} (hPO : (rootPrepare hm T' R).Refines O)
    (A_base : ControlledPacketTests F b O ι) (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (i : ι) (sign : Bool) (j l : Fin m) (w : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    ((preparedOverlayEvaluation (rootPrepare hm T') (rootPrepare_refines hm T') ev hPO
        (E_base i)).background sign j l).jet w z =
      ((E_base i).background sign j l).jet w z :=
  (hspec.2.2.2.1 R O hPO (A_base.test i) (E_base i) sign j l w z).1

/-- The output logarithm jets are the packet evaluation's logarithm jets. -/
private theorem derivOutputLogarithm_jet_eq {C : PacketCore Tag F n b} {D : PacketData C}
    (hm : 0 < m) {g : Bool → LiftedFunction Tag (n + k)}
    (T' : PacketTailCore C D ⟨0, hm⟩ 0 g) (core : PacketCore Tag F n b)
    (hcut : core.Cutoff = C.Cutoff)
    (ev : PreparedOverlayEvaluate C core (rootPrepare hm T') (rootPrepare_refines hm T'))
    (hspec : DerivEvaluateSpec hm T' core hcut ev)
    {ι : Type} {R O : PacketRequest m n k b} (hPO : (rootPrepare hm T' R).Refines O)
    (A_base : ControlledPacketTests F b O ι) (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (i : ι) (sign : Bool) (j l : Fin m) (w : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    ((preparedOverlayEvaluation (rootPrepare hm T') (rootPrepare_refines hm T') ev hPO
        (E_base i)).logarithm sign j l).jet w z =
      ((E_base i).logarithm sign j l).jet w z :=
  (hspec.2.2.2.1 R O hPO (A_base.test i) (E_base i) sign j l w z).2


/-! ## Transporting sources, atoms and loss control to the derivative core -/

/-- Casting a type element down and back up returns it. -/
private theorem cast_symm_cast {α β : Sort u} (h : α = β) (a : α) :
    cast h.symm (cast h a) = a := by
  cases h
  rfl

/-- Casting a type element up and back down returns it. -/
private theorem cast_cast_symm {α β : Sort u} (h : α = β) (c : β) :
    cast h (cast h.symm c) = c := by
  cases h
  rfl

/-- A source mechanism of the packet is a source mechanism of the derivative core:
only the cutoff rule, which both cores share, changes type. -/
private def sourceMechanismCast {C : PacketCore Tag F n b} (core : PacketCore Tag F n b)
    (hcut : core.Cutoff = C.Cutoff) {j : Fin m} (mec : SourceMechanism C j) :
    SourceMechanism core j :=
  match mec with
  | .cutoff rule node earlier dependent child_later cosineNode later =>
      .cutoff (cast hcut.symm rule) node earlier dependent child_later cosineNode later
  | .join node earlier => .join node earlier

/-- The mechanism cast keeps the join index. -/
private theorem sourceMechanismCast_joinIndex {C : PacketCore Tag F n b}
    (core : PacketCore Tag F n b) (hcut : core.Cutoff = C.Cutoff) {j : Fin m}
    (mec : SourceMechanism C j) :
    (sourceMechanismCast core hcut mec).joinIndex = mec.joinIndex := by
  cases mec <;> rfl

/-- The mechanism cast keeps the permitted baseline. -/
private theorem sourceMechanismCast_baseline {C : PacketCore Tag F n b}
    (core : PacketCore Tag F n b) (hcut : core.Cutoff = C.Cutoff) {j : Fin m}
    (mec : SourceMechanism C j) {R O : PacketRequest m n k b} {T : PacketTest F n b O}
    (hRO : R.Refines O) (sign : Bool) (z : ℂ) :
    (sourceMechanismCast core hcut mec).baseline sign (T.weaken hRO) z =
      mec.baseline sign T z := by
  cases mec with
  | cutoff rule node earlier dependent child_later cosineNode later =>
      cases cosineNode <;> rfl
  | join node earlier => rfl

/-- The mechanism cast keeps the region: the cutoff domains and cutoff jets of the
two evaluations agree. -/
private theorem sourceMechanismCast_region {C : PacketCore Tag F n b}
    (core : PacketCore Tag F n b) (hcut : core.Cutoff = C.Cutoff)
    {R O : PacketRequest m n k b} {T : PacketTest F n b O} (hRO : R.Refines O)
    (hback : R.backstep = O.backstep)
    {E : PacketEvaluation C T} {E' : PacketEvaluation core (T.weaken hRO)}
    (hCD : ∀ c, E'.cutoffDomain c = E.cutoffDomain (cast hcut c))
    (hCJ : ∀ c word z, (E'.cutoff c).jet word z = (E.cutoff (cast hcut c)).jet word z)
    {j : Fin m} (mec : SourceMechanism C j) (sign : Bool) :
    (sourceMechanismCast core hcut mec).region E' sign = mec.region E sign := by
  cases mec with
  | cutoff rule node earlier dependent child_later cosineNode later =>
      have hcast : cast hcut (cast hcut.symm rule) = rule := cast_cast_symm hcut rule
      have hCD' : E'.cutoffDomain (cast hcut.symm rule) = E.cutoffDomain rule := by
        rw [hCD, hcast]
      have hfun : (E.cutoff (cast hcut (cast hcut.symm rule))).jet = (E.cutoff rule).jet :=
        congrArg (fun c => (E.cutoff c).jet) hcast
      have hCJ' : ∀ word z,
          (E'.cutoff (cast hcut.symm rule)).jet word z = (E.cutoff rule).jet word z := by
        intro word z
        exact (hCJ (cast hcut.symm rule) word z).trans (congrFun (congrFun hfun word) z)
      ext z
      simp only [sourceMechanismCast, SourceMechanism.region, hCD', hCJ']
  | join node earlier =>
    exact congrArg BandRoom.collar (T.weaken_room_of_backstep hRO hback sign node)



/-- `liftedDefect` depends only on the jet family at the point. -/
private theorem liftedDefect_congr_on_jet {d : ℕ} {Tag : Type} {g₁ g₂ : LiftedFunction Tag d}
    {D₁ D₂ : Set ℂ} {I : ℂ → ComplexSpace d}
    {L₁ : LiftedEvaluation g₁ D₁ I} {L₂ : LiftedEvaluation g₂ D₂ I}
    (hD : IsOpen D₁)
    (hjet : ∀ (u : List (ComplexDerivativeSlot d)) {y : ℂ}, y ∈ D₁ → L₁.jet u y = L₂.jet u y)
    (word : List (ComplexDerivativeSlot d)) (direction : DefectDirection d) {z : ℂ}
    (hz : z ∈ D₁) :
    liftedDefect L₁ word direction z = liftedDefect L₂ word direction z := by
  cases direction with
  | independent jj => simp only [liftedDefect, hjet _ hz]
  | path =>
      simp only [liftedDefect]
      have hev : L₁.jet word =ᶠ[𝓝 z] L₂.jet word := by
        filter_upwards [hD.mem_nhds hz] with y hy
        exact hjet word hy
      rw [hev.fderiv_eq]


/-! ## Independence of the transition composite on the atom representatives -/

/-- Two functions have the same independent jets at a point. -/
private def JetEqAt {d : ℕ} (f g : ComplexSpace d → ℂ) (x : ComplexSpace d) : Prop :=
  ∀ w, complexIndependentJet w f x = complexIndependentJet w g x

/-- Jets of a constant multiple. -/
private theorem independentJet_constMul {d : ℕ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    {f : ComplexSpace d → ℂ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (c : ℂ) :
    ∀ (w : List (ComplexDerivativeSlot d)) {x : ComplexSpace d}, x ∈ U →
      complexIndependentJet w (fun y => c * f y) x = c * complexIndependentJet w f x := by
  intro w
  induction w with
  | nil => intro x _; rfl
  | cons s rest ih =>
      intro x hx
      have he : complexIndependentJet rest (fun y => c * f y) =ᶠ[𝓝 x]
          (fun y => c * complexIndependentJet rest f y) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact ih hy
      have hdiff : DifferentiableAt ℝ (complexIndependentJet rest f) x :=
        ((independentJet_smooth hU hf rest).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
      simp only [complexIndependentJet]
      rw [he.fderiv_eq]
      simp only [fderiv_const_mul hdiff, ContinuousLinearMap.smul_apply, smul_eq_mul]

private theorem jetEqAt_constMul {d : ℕ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    {f f' : ComplexSpace d → ℂ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hf' : ContDiffOn ℝ (⊤ : ℕ∞) f' U) {x : ComplexSpace d} (hx : x ∈ U) (c : ℂ)
    (h : JetEqAt f f' x) : JetEqAt (fun y => c * f y) (fun y => c * f' y) x := by
  intro w
  rw [independentJet_constMul hU hf c w hx, independentJet_constMul hU hf' c w hx, h w]

private theorem jetEqAt_add {d : ℕ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    {f f' g g' : ComplexSpace d → ℂ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hf' : ContDiffOn ℝ (⊤ : ℕ∞) f' U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    (hg' : ContDiffOn ℝ (⊤ : ℕ∞) g' U) {x : ComplexSpace d} (hx : x ∈ U)
    (hff' : JetEqAt f f' x) (hgg' : JetEqAt g g' x) :
    JetEqAt (fun y => f y + g y) (fun y => f' y + g' y) x := by
  intro w
  rw [independentJet_add hU hf hg w hx, independentJet_add hU hf' hg' w hx, hff' w, hgg' w]

private theorem jetEqAt_sub {d : ℕ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    {f f' g g' : ComplexSpace d → ℂ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hf' : ContDiffOn ℝ (⊤ : ℕ∞) f' U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    (hg' : ContDiffOn ℝ (⊤ : ℕ∞) g' U) {x : ComplexSpace d} (hx : x ∈ U)
    (hff' : JetEqAt f f' x) (hgg' : JetEqAt g g' x) :
    JetEqAt (fun y => f y - g y) (fun y => f' y - g' y) x := by
  have hneg : JetEqAt (fun y => (-1 : ℂ) * g y) (fun y => (-1 : ℂ) * g' y) x :=
    jetEqAt_constMul hU hg hg' hx (-1) hgg'
  have hgc : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (-1 : ℂ) * g y) U :=
    ContDiffOn.mul contDiffOn_const hg
  have hgc' : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (-1 : ℂ) * g' y) U :=
    ContDiffOn.mul contDiffOn_const hg'
  have := jetEqAt_add hU hf hf' hgc hgc' hx hff' hneg
  simpa only [sub_eq_add_neg, neg_one_mul] using this

private theorem jetEqAt_mul {d : ℕ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    {f f' g g' : ComplexSpace d → ℂ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hf' : ContDiffOn ℝ (⊤ : ℕ∞) f' U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    (hg' : ContDiffOn ℝ (⊤ : ℕ∞) g' U) {x : ComplexSpace d} (hx : x ∈ U)
    (hff' : JetEqAt f f' x) (hgg' : JetEqAt g g' x) :
    JetEqAt (fun y => f y * g y) (fun y => f' y * g' y) x := by
  intro w
  rw [independentJet_mul hU hf hg w hx, independentJet_mul hU hf' hg' w hx]
  apply list_sum_congr
  intro p _
  rw [hff' p.1, hgg' p.2]

private theorem jetEqAt_exp {d : ℕ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    {f f' : ComplexSpace d → ℂ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hf' : ContDiffOn ℝ (⊤ : ℕ∞) f' U) {x : ComplexSpace d} (hx : x ∈ U)
    (h : JetEqAt f f' x) :
    JetEqAt (fun y => Complex.exp (f y)) (fun y => Complex.exp (f' y)) x := by
  intro w
  have hdf : ∀ u y, y ∈ U → DifferentiableAt ℝ (complexIndependentJet u f) y :=
    fun u y hy => ((independentJet_smooth hU hf u).contDiffAt (hU.mem_nhds hy)).differentiableAt
      (by simp)
  have hdf' : ∀ u y, y ∈ U → DifferentiableAt ℝ (complexIndependentJet u f') y :=
    fun u y hy => ((independentJet_smooth hU hf' u).contDiffAt (hU.mem_nhds hy)).differentiableAt
      (by simp)
  rw [expJetForm_correct w f U hU hdf x hx, expJetForm_correct w f' U hU hdf' x hx]
  have hmain : expJetEval (expJetForm w) f x = expJetEval (expJetForm w) f' x := by
    unfold expJetEval
    apply list_sum_congr
    intro p _
    obtain ⟨c, us⟩ := p
    have hmap : (us.map fun u => complexIndependentJet u f x)
        = (us.map fun u => complexIndependentJet u f' x) := by
      apply List.map_congr_left
      intro u _
      exact h u
    simp only [hmap]
  rw [hmain]
  exact congrArg (fun t => expJetEval (expJetForm w) f' x * Complex.exp t) (h [])

private theorem jetEqAt_finsetSum {d : ℕ} {ι : Type} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (s : Finset ι) {F G : ι → ComplexSpace d → ℂ} {x : ComplexSpace d} (hx : x ∈ U)
    (hFG : ∀ a ∈ s, JetEqAt (F a) (G a) x)
    (hF : ∀ a ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (F a) U)
    (hG : ∀ a ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (G a) U) :
    JetEqAt (fun y => ∑ a ∈ s, F a y) (fun y => ∑ a ∈ s, G a y) x := by
  classical
  induction s using Finset.induction with
  | empty =>
      intro w
      simp
  | insert a s ha ih =>
      have hFG' : ∀ b ∈ s, JetEqAt (F b) (G b) x := fun b hb => hFG b (Finset.mem_insert_of_mem hb)
      have hF' : ∀ b ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (F b) U :=
        fun b hb => hF b (Finset.mem_insert_of_mem hb)
      have hG' : ∀ b ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (G b) U :=
        fun b hb => hG b (Finset.mem_insert_of_mem hb)
      have ih' := ih hFG' hF' hG'
      have hFs : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ∑ b ∈ s, F b y) U :=
        ContDiffOn.sum fun b hb => hF' b hb
      have hGs : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ∑ b ∈ s, G b y) U :=
        ContDiffOn.sum fun b hb => hG' b hb
      have := jetEqAt_add hU (hF a (Finset.mem_insert_self a s))
        (hG a (Finset.mem_insert_self a s)) hFs hGs hx
        (hFG a (Finset.mem_insert_self a s)) ih'
      simpa only [Finset.sum_insert ha] using this

/-- The scalar transition composite of one retained truncation. -/
private def transitionComposite {d : ℕ} (p : ComplexSpace d → ℂ)
    (cs : ℝ → ComplexSpace d → ℂ) (r : ComplexSpace d → ℂ) (terms : Finset ℝ) :
    ComplexSpace d → ℂ :=
  fun y => p y - ∑ a ∈ terms, Complex.exp (-(a : ℂ) * Complex.exp (r y)) * cs a y

/-- With no retained children the transition composite is its parent. -/
private theorem transitionComposite_empty {d : ℕ} (p : ComplexSpace d → ℂ)
    (cs : ℝ → ComplexSpace d → ℂ) (r : ComplexSpace d → ℂ) :
    transitionComposite p cs r ∅ = p := by
  funext y
  simp [transitionComposite]

/-- The jets of the transition composite at a point depend only on the jets of its
parent, exponent and children at that point. -/
private theorem jetEqAt_transitionComposite {d : ℕ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) {p p' r r' : ComplexSpace d → ℂ} {cs cs' : ℝ → ComplexSpace d → ℂ}
    {terms : Finset ℝ}
    (hp : ContDiffOn ℝ (⊤ : ℕ∞) p U) (hp' : ContDiffOn ℝ (⊤ : ℕ∞) p' U)
    (hr : ContDiffOn ℝ (⊤ : ℕ∞) r U) (hr' : ContDiffOn ℝ (⊤ : ℕ∞) r' U)
    (hc : ∀ a ∈ terms, ContDiffOn ℝ (⊤ : ℕ∞) (cs a) U)
    (hc' : ∀ a ∈ terms, ContDiffOn ℝ (⊤ : ℕ∞) (cs' a) U)
    {x : ComplexSpace d} (hx : x ∈ U)
    (hpe : JetEqAt p p' x) (hre : JetEqAt r r' x)
    (hce : ∀ a ∈ terms, JetEqAt (cs a) (cs' a) x) :
    JetEqAt (transitionComposite p cs r terms) (transitionComposite p' cs' r' terms) x := by
  have hE : JetEqAt (fun y => Complex.exp (r y)) (fun y => Complex.exp (r' y)) x :=
    jetEqAt_exp hU hr hr' hx hre
  have hEc : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Complex.exp (r y)) U := hr.cexp
  have hEc' : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Complex.exp (r' y)) U := hr'.cexp
  have hW : ∀ a : ℝ, JetEqAt (fun y => Complex.exp (-(a : ℂ) * Complex.exp (r y)))
      (fun y => Complex.exp (-(a : ℂ) * Complex.exp (r' y))) x := by
    intro a
    exact jetEqAt_exp hU (ContDiffOn.mul contDiffOn_const hEc)
      (ContDiffOn.mul contDiffOn_const hEc') hx
      (jetEqAt_constMul hU hEc hEc' hx (-(a : ℂ)) hE)
  have hWc : ∀ a : ℝ, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => Complex.exp (-(a : ℂ) * Complex.exp (r y))) U :=
    fun a => ContDiffOn.cexp (ContDiffOn.mul contDiffOn_const hEc)
  have hWc' : ∀ a : ℝ, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => Complex.exp (-(a : ℂ) * Complex.exp (r' y))) U :=
    fun a => ContDiffOn.cexp (ContDiffOn.mul contDiffOn_const hEc')
  have hS : JetEqAt
      (fun y => ∑ a ∈ terms, Complex.exp (-(a : ℂ) * Complex.exp (r y)) * cs a y)
      (fun y => ∑ a ∈ terms, Complex.exp (-(a : ℂ) * Complex.exp (r' y)) * cs' a y) x :=
    jetEqAt_finsetSum hU terms hx
      (fun a ha => jetEqAt_mul hU (hWc a) (hWc' a) (hc a ha) (hc' a ha) hx (hW a) (hce a ha))
      (fun a ha => (hWc a).mul (hc a ha)) (fun a ha => (hWc' a).mul (hc' a ha))
  have hSc : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => ∑ a ∈ terms, Complex.exp (-(a : ℂ) * Complex.exp (r y)) * cs a y) U :=
    ContDiffOn.sum fun a ha => ContDiffOn.mul (hWc a) (hc a ha)
  have hSc' : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => ∑ a ∈ terms, Complex.exp (-(a : ℂ) * Complex.exp (r' y)) * cs' a y) U :=
    ContDiffOn.sum fun a ha => ContDiffOn.mul (hWc' a) (hc' a ha)
  exact jetEqAt_sub hU hp hp' hSc hSc' hx hpe hS



/-! ## An evaluation of the transition formula from an evaluation of the core -/

section TransitionFormula

variable {C : PacketCore Tag F n b}

private theorem mem_atoms_sum {C : PacketCore Tag F n b} (a : PacketAtom C)
    (fs : List (PacketFormula C)) :
    a ∈ (PacketFormula.sum fs).atoms ↔ ∃ f ∈ fs, a ∈ f.atoms := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.atoms]
  | cons f fs ih =>
    change a ∈ f.atoms ++ (PacketFormula.sum fs).atoms ↔ _
    simp only [List.mem_append, ih, List.mem_cons]
    aesop

private theorem regular_sum (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (fs : List (PacketFormula C)) (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).RegularAt v x ↔ ∀ f ∈ fs, f.RegularAt v x := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.RegularAt]
  | cons f fs ih =>
    change f.RegularAt v x ∧ (PacketFormula.sum fs).RegularAt v x ↔ _
    simp only [ih, List.mem_cons, forall_eq_or_imp]

private theorem packetFormula_eval_sum (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (fs : List (PacketFormula C)) (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).eval v x = (fs.map fun f => f.eval v x).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change f.eval v x + (PacketFormula.sum fs).eval v x = _
    rw [ih]
    rfl

private theorem transition_eval_eq (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (sign : Bool) (j : Fin m) (α : Space j.val) (l : List ℝ)
    (x : ComplexSpace (n + k)) :
    (PacketFormula.transition sign j α l).eval v x =
      v (.raw sign ⟨j.castSucc, α⟩) x -
        ((l.map fun (a : ℝ) => Complex.exp (-(a : ℂ) * Complex.exp (v (.logarithm sign j j) x)) *
          v (.raw sign (PacketLabel.child j α a)) x).sum) := by
  simp only [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
    PacketFormula.eval, packetFormula_eval_sum, List.map_map, Function.comp_def,
    neg_one_mul, sub_eq_add_neg]

private theorem transition_regular (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ)
    (x : ComplexSpace (n + k)) :
    (PacketFormula.transition sign j α terms).RegularAt v x := by
  simp [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
    PacketFormula.RegularAt, regular_sum]

private theorem mem_atoms_transition_iff (sign : Bool) (j : Fin m) (α : Space j.val)
    (terms : List ℝ) (a : PacketAtom C) :
    a ∈ (PacketFormula.transition sign j α terms).atoms ↔
      a = .raw sign ⟨j.castSucc, α⟩ ∨
        ∃ γ ∈ terms, a = .logarithm sign j j ∨ a = .raw sign (PacketLabel.child j α γ) := by
  simp [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
    PacketFormula.atoms, mem_atoms_sum]

end TransitionFormula

/-- A supported packet source is a supported source of the derivative core: only the
core's cutoff type changes, and its region, baseline and cost are the packet's. -/
private def packetSourceTransport {C : PacketCore Tag F n b}
    (core : PacketCore Tag F n b) (hcut : core.Cutoff = C.Cutoff)
    {R O : PacketRequest m n k b} {T : PacketTest F n b O} (hRO : R.Refines O)
    (hback : R.backstep = O.backstep)
    {E : PacketEvaluation C T} {E' : PacketEvaluation core (T.weaken hRO)}
    (hBRD : ∀ (l : Fin m) (sign : Bool) (α : PacketLabel m),
      E'.backgroundRawDomain l sign α = E.backgroundRawDomain l sign α)
    (hBJ : ∀ (sign : Bool) (j l : Fin m) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ),
      (E'.background sign j l).jet word z = (E.background sign j l).jet word z)
    (hCD : ∀ c, E'.cutoffDomain c = E.cutoffDomain (cast hcut c))
    (hCJ : ∀ c (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ),
      (E'.cutoff c).jet word z = (E.cutoff (cast hcut c)).jet word z)
    {sign : Bool} {j : Fin m} {H H' : RateThreshold m}
    (hReady : ∀ u : ℝ, H'.Ready T.path u → H.Ready T.path u)
    (P : PacketSource E sign j H) : PacketSource E' sign j H' where
  mechanism := sourceMechanismCast core hcut P.mechanism
  value := P.value
  support := by
    intro z hz
    rw [sourceMechanismCast_region core hcut hRO hback hCD hCJ P.mechanism sign]
    exact P.support hz
  cost := P.cost
  costLower := P.costLower
  costLower_positive := P.costLower_positive
  cost_comparison := by
    intro z hz hready hv
    rw [sourceMechanismCast_baseline core hcut P.mechanism hRO sign z]
    exact P.cost_comparison z (T.weaken_domain_subset hRO hz) (hReady _ hready) hv
  cost_positive := by
    intro z hz hready hv
    exact P.cost_positive z (T.weaken_domain_subset hRO hz) (hReady _ hready) hv
  prefactor := P.prefactor
  prefactor_positive := P.prefactor_positive
  precision := P.precision
  precision_positive := P.precision_positive
  estimate := by
    intro z hz hready
    exact P.estimate z (T.weaken_domain_subset hRO hz) (hReady _ hready)

/-- Keep each background term on its actual occurrence. The defect identity
uses equal jets on the open band room around that point.
Source: 03-separation.tex:174–205 and 04-calculus.tex:101–109,407–429. -/
private def sourceDecompositionTransport {C : PacketCore Tag F n b}
    (core : PacketCore Tag F n b) (hcut : core.Cutoff = C.Cutoff)
    {R O : PacketRequest m n k b} {T : PacketTest F n b O} (hRO : R.Refines O)
    (hback : R.backstep = O.backstep)
    {E : PacketEvaluation C T} {E' : PacketEvaluation core (T.weaken hRO)}
    (hBRD : ∀ (l : Fin m) (sign : Bool) (α : PacketLabel m),
      E'.backgroundRawDomain l sign α = E.backgroundRawDomain l sign α)
    (hBJ : ∀ (sign : Bool) (j l : Fin m) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ),
      (E'.background sign j l).jet word z = (E.background sign j l).jet word z)
    (hCD : ∀ c, E'.cutoffDomain c = E.cutoffDomain (cast hcut c))
    (hCJ : ∀ c (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ),
      (E'.cutoff c).jet word z = (E.cutoff (cast hcut c)).jet word z)
    {sign : Bool} {j : Fin m} {H H' : RateThreshold m}
    (hReady : ∀ u : ℝ, H'.Ready T.path u → H.Ready T.path u)
    {a : PacketAtom C} {a' : PacketAtom core} (haDom : a'.domain E' = a.domain E)
    (haJet : ∀ (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ),
      z ∈ (T.geometry.room sign j).domain →
        (a'.evaluation E').jet word z = (a.evaluation E).jet word z)
    (region : (T.weaken hRO).sourceRegion H' sign j a' ⊆ T.sourceRegion H sign j a)
    {word : List (ComplexDerivativeSlot (n + k))} {direction : DefectDirection (n + k)}
    (D : SourceDecomposition E sign j a word direction H) :
    SourceDecomposition E' sign j a' word direction H' where
  count := D.count
  source := fun q =>
    packetSourceTransport core hcut hRO hback hBRD hBJ hCD hCJ hReady (sourceOnUse (T.sourceRegion H sign j a) (D.source q))
  atom_domain := by
    intro z hz
    rw [haDom]
    exact D.atom_domain (region hz)
  exact_sum := by
    intro z hused
    have hz : z ∈ (T.geometry.room sign j).domain := (region hused).1.1.1
    have hdef : liftedDefect (a'.evaluation E') word direction z
        = liftedDefect (a.evaluation E) word direction z := by
      cases direction with
      | independent jj => simp only [liftedDefect, haJet _ _ hz]
      | path =>
          simp only [liftedDefect]
          have hev : (a'.evaluation E').jet word =ᶠ[𝓝 z] (a.evaluation E).jet word := by
            filter_upwards [(T.geometry.room sign j).isOpen_domain.mem_nhds hz] with y hy
            exact haJet word y hy
          rw [hev.fderiv_eq]
    rw [hdef, D.exact_sum z (region hused)]
    exact Finset.sum_congr rfl fun q _ =>
      (sourceOnUse_value _ (D.source q) (region hused)).symm
  root_count := D.root_count

/-- Independent jets agree on an open set where the functions agree. -/
private theorem cIJ_congr_on_open {d : ℕ} {f g : ComplexSpace d → ℂ}
    {O : Set (ComplexSpace d)} (hO : IsOpen O) (hfg : Set.EqOn f g O) :
    ∀ word : List (ComplexDerivativeSlot d),
      Set.EqOn (complexIndependentJet word f) (complexIndependentJet word g) O
  | [] => hfg
  | (j, b) :: rest => fun z hz => by
    have hev : complexIndependentJet rest f =ᶠ[nhds z] complexIndependentJet rest g := by
      filter_upwards [hO.mem_nhds hz] with w hw
      exact cIJ_congr_on_open hO hfg rest hw
    show fderiv ℝ (complexIndependentJet rest f) z _ = fderiv ℝ (complexIndependentJet rest g) z _
    rw [hev.fderiv_eq]

/-- Two representatives of one lifted function with the same tag have the same independent
jets at a point of both domains. -/
private theorem rep_jet_eq {Tag : Type} {d : ℕ} {g : LiftedFunction Tag d} {r s : g.Representative}
    (hrs : g.tag r = g.tag s) {x : ComplexSpace d} (hr : x ∈ g.domain r) (hs : x ∈ g.domain s)
    (w : List (ComplexDerivativeSlot d)) :
    complexIndependentJet w (g.value r) x = complexIndependentJet w (g.value s) x :=
  cIJ_congr_on_open ((g.domain_open r).inter (g.domain_open s)) (g.overlap r s hrs)
    w ⟨hr, hs⟩

/-- At a point of the domain of a lifted evaluation, its jets are those of a representative of
its lift that contains the point. -/
private theorem liftedEvaluation_rep_at {Tag : Type} {d : ℕ} {g : LiftedFunction Tag d}
    {D : Set ℂ} {input : ℂ → ComplexSpace d} (L : LiftedEvaluation g D input) {z : ℂ}
    (hz : z ∈ D) :
    ∃ r : g.Representative, input z ∈ g.domain r ∧ g.tag r = L.lift ∧
      ∀ word, L.jet word z = complexIndependentJet word (g.value r) (input z) := by
  obtain ⟨W, r, -, hzW, htag, hrep⟩ := L.locally_represented z hz
  exact ⟨r, (hrep z ⟨hzW, hz⟩).1, htag, fun word => (hrep z ⟨hzW, hz⟩).2 word⟩

/-- Local formula of a transition of an evaluation whose parent, logarithm and retained children
have jets at a point equal to those of a composite `Pf - ∑ exp(-c exp(Rf)) Cf c` (with smooth
data near the point): the formula's jets at that point are the composite's. The representatives
are those of the evaluation's own atoms at the point. -/
private theorem transition_local_of_jets {C0 : PacketCore Tag F n b} {R' : PacketRequest m n k b}
    {T : PacketTest F n b R'} (E' : PacketEvaluation C0 T) (sign : Bool) (j : Fin m)
    (α : Space j.val) (terms : Finset ℝ)
    {z : ℂ} (hparent : z ∈ E'.domain sign ⟨j.castSucc, α⟩)
    (hchild : ∀ c ∈ terms, z ∈ E'.domain sign (PacketLabel.child j α c))
    (hz : z ∈ (T.geometry.room sign j).fringe)
    (Pf Rf : ComplexSpace (n + k) → ℂ) (Cf : ℝ → ComplexSpace (n + k) → ℂ)
    (U : Set (ComplexSpace (n + k))) (hU : IsOpen U) (hxU : T.input z ∈ U)
    (hPc : ContDiffOn ℝ (⊤ : ℕ∞) Pf U) (hRc : ContDiffOn ℝ (⊤ : ℕ∞) Rf U)
    (hCc : ∀ c ∈ terms, ContDiffOn ℝ (⊤ : ℕ∞) (Cf c) U)
    (hpar : ∀ w, (E'.raw sign ⟨j.castSucc, α⟩).jet w z = complexIndependentJet w Pf (T.input z))
    (hlog : ∀ w, (E'.logarithm sign j j).jet w z = complexIndependentJet w Rf (T.input z))
    (hchl : ∀ c ∈ terms, ∀ w, (E'.raw sign (PacketLabel.child j α c)).jet w z =
      complexIndependentJet w (Cf c) (T.input z)) :
    ∃ (W : Set (ComplexSpace (n + k))) (v : PacketAtom C0 → ComplexSpace (n + k) → ℂ),
      IsOpen W ∧ T.input z ∈ W ∧
      (∀ a ∈ (PacketFormula.transition sign j α terms.toList).atoms,
        ∃ r : a.function.Representative, a.function.tag r = (a.evaluation E').lift ∧
          W ⊆ a.function.domain r ∧ Set.EqOn (v a) (a.function.value r) W) ∧
      (∀ x ∈ W, (PacketFormula.transition sign j α terms.toList).RegularAt v x) ∧
      ∀ word, complexIndependentJet word
          ((PacketFormula.transition sign j α terms.toList).eval v) (T.input z) =
        complexIndependentJet word (transitionComposite Pf Cf Rf terms) (T.input z) := by
  classical
  set f := PacketFormula.transition sign j α terms.toList with hf
  -- the atoms that are chosen: the logarithm and the atoms of the formula
  set A : List (PacketAtom C0) := PacketAtom.logarithm sign j j :: f.atoms with hA
  have hfA : ∀ a ∈ f.atoms, a ∈ A := fun a ha => List.mem_cons_of_mem _ ha
  -- every chosen atom has a representative at the point, with the atom's jets there
  have hatom : ∀ a ∈ A, ∃ r : a.function.Representative,
      T.input z ∈ a.function.domain r ∧ a.function.tag r = (a.evaluation E').lift ∧
      ∀ word, (a.evaluation E').jet word z =
        complexIndependentJet word (a.function.value r) (T.input z) := by
    intro a ha
    have hza : z ∈ a.domain E' := by
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hz.1
      rcases (mem_atoms_transition_iff sign j α terms.toList a).mp ha with rfl | ⟨c, hc, rfl | rfl⟩
      · exact hparent
      · exact hz.1
      · exact hchild c (Finset.mem_toList.mp hc)
    exact liftedEvaluation_rep_at (a.evaluation E') hza
  choose r hr using hatom
  let dom : PacketAtom C0 → Set (ComplexSpace (n + k)) := fun a =>
    if h : a ∈ A then a.function.domain (r a h) else Set.univ
  let v : PacketAtom C0 → ComplexSpace (n + k) → ℂ := fun a =>
    if h : a ∈ A then a.function.value (r a h) else fun _ => 0
  let W : Set (ComplexSpace (n + k)) := ⋂ a ∈ A.toFinset, dom a
  have hdom_open : ∀ a, IsOpen (dom a) := by
    intro a
    dsimp only [dom]
    split_ifs
    · exact a.function.domain_open _
    · exact isOpen_univ
  have hW : IsOpen W := isOpen_biInter_finset fun a _ => hdom_open a
  have hxW : T.input z ∈ W := by
    refine Set.mem_iInter₂.mpr fun a ha => ?_
    have ha' : a ∈ A := List.mem_toFinset.mp ha
    simp only [dom, dif_pos ha']
    exact (hr a ha').1
  have hWdom : ∀ a (ha : a ∈ A), W ⊆ a.function.domain (r a ha) := by
    intro a ha x hx
    have hx' := Set.mem_iInter₂.mp hx a (List.mem_toFinset.mpr ha)
    simpa only [dom, dif_pos ha] using hx'
  have hvW : ∀ a (ha : a ∈ A), Set.EqOn (v a) (a.function.value (r a ha)) W := by
    intro a ha x _
    simp only [v, dif_pos ha]
  have hvcij : ∀ a (ha : a ∈ A) (w : List (ComplexDerivativeSlot (n + k))),
      complexIndependentJet w (v a) (T.input z) = (a.evaluation E').jet w z := by
    intro a ha w
    rw [(hr a ha).2.2 w]
    exact cIJ_congr_on_open hW (hvW a ha) w hxW
  have hmemP : PacketAtom.raw sign ⟨j.castSucc, α⟩ ∈ A :=
    hfA _ ((mem_atoms_transition_iff sign j α terms.toList _).mpr (Or.inl rfl))
  have hmemL : PacketAtom.logarithm sign j j ∈ A := List.mem_cons_self
  have hmemC : ∀ c ∈ terms, PacketAtom.raw sign (PacketLabel.child j α c) ∈ A := fun c hc =>
    hfA _ ((mem_atoms_transition_iff sign j α terms.toList _).mpr
      (Or.inr ⟨c, Finset.mem_toList.mpr hc, Or.inr rfl⟩))
  refine ⟨W, v, hW, hxW, ?_, ?_, ?_⟩
  · intro a ha
    exact ⟨r a (hfA a ha), (hr a (hfA a ha)).2.1, hWdom a (hfA a ha), hvW a (hfA a ha)⟩
  · intro x _
    exact transition_regular v sign j α terms.toList x
  intro word
  -- jet agreement of the chosen atoms at the point
  have hxU' : T.input z ∈ W ∩ U := ⟨hxW, hxU⟩
  have hU' : IsOpen (W ∩ U) := hW.inter hU
  have hJp : JetEqAt (v (PacketAtom.raw sign ⟨j.castSucc, α⟩)) Pf (T.input z) :=
    fun w => by rw [hvcij _ hmemP w]; exact hpar w
  have hJL : JetEqAt (v (PacketAtom.logarithm sign j j)) Rf (T.input z) :=
    fun w => by rw [hvcij _ hmemL w]; exact hlog w
  have hJC : ∀ c ∈ terms, JetEqAt (fun y => v (PacketAtom.raw sign (PacketLabel.child j α c)) y)
      (Cf c) (T.input z) := fun c hc w => by
    show complexIndependentJet w (v (PacketAtom.raw sign (PacketLabel.child j α c))) _ = _
    rw [hvcij _ (hmemC c hc) w]
    exact hchl c hc w
  -- smoothness of the formula's atoms on the common open set
  have hcontr : ∀ a (ha : a ∈ A), ContDiffOn ℝ (⊤ : ℕ∞) (v a) (W ∩ U) := by
    intro a ha
    exact ((a.function.smooth (r a ha)).mono (fun x hx => hWdom a ha hx.1)).congr
      (fun x hx => hvW a ha hx.1)
  have hVpc := hcontr _ hmemP
  have hVLc := hcontr _ hmemL
  have hVCc : ∀ c ∈ terms, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => v (PacketAtom.raw sign (PacketLabel.child j α c)) y) (W ∩ U) := fun c hc =>
    hcontr _ (hmemC c hc)
  have hcomp := jetEqAt_transitionComposite (p := v (PacketAtom.raw sign ⟨j.castSucc, α⟩))
    (p' := Pf) (r := v (PacketAtom.logarithm sign j j)) (r' := Rf)
    (cs := fun c y => v (PacketAtom.raw sign (PacketLabel.child j α c)) y) (cs' := Cf)
    (terms := terms) hU' hVpc (hPc.mono Set.inter_subset_right) hVLc
    (hRc.mono Set.inter_subset_right) hVCc (fun c hc => (hCc c hc).mono Set.inter_subset_right)
    hxU' hJp hJL hJC
  have hfe : f.eval v = transitionComposite (v (PacketAtom.raw sign ⟨j.castSucc, α⟩))
      (fun c y => v (PacketAtom.raw sign (PacketLabel.child j α c)) y)
      (v (PacketAtom.logarithm sign j j)) terms := by
    funext y
    rw [hf, transition_eval_eq]
    simp only [transitionComposite]
    congr 1
    exact Finset.sum_map_toList _ _
  rw [hfe]
  exact hcomp word

/-- A sum over a finset, written over its subtype, equals the sum over the finset when the
summands agree. -/
private theorem sum_subtype_eq_finset {s : Finset ℝ} {β : Type} [AddCommMonoid β]
    (F : s → β) (G : ℝ → β) (hFG : ∀ a : s, F a = G a) :
    ∑ a : s, F a = ∑ c ∈ s, G c := by
  rw [← Finset.sum_coe_sort s G]
  exact Finset.sum_congr rfl fun a _ => hFG a

/-- The normalization formula evaluates to the exponential of the weighted logarithms. -/
private theorem normalization_eval_eq {C0 : PacketCore Tag F n b}
    (v : PacketAtom C0 → ComplexSpace (n + k) → ℂ) (sign : Bool) (j : Fin m) (ν : Space m)
    (x : ComplexSpace (n + k)) :
    (PacketFormula.normalization sign j ν : PacketFormula C0).eval v x =
      Complex.exp (∑ l : Fin m, (ν l : ℂ) * Complex.exp (v (.logarithm sign j l) x)) := by
  simp only [PacketFormula.normalization, PacketFormula.eval, packetFormula_eval_sum,
    List.map_ofFn, List.sum_ofFn, PacketFormula.eval]
  rfl

/-- The atoms of the normalization formula are logarithms of the band. -/
private theorem normalization_atom_mem {C0 : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (ν : Space m) (a : PacketAtom C0)
    (ha : a ∈ (PacketFormula.normalization sign j ν : PacketFormula C0).atoms) :
    a ∈ List.ofFn (fun l : Fin m => PacketAtom.logarithm sign j l) := by
  simp only [PacketFormula.normalization, PacketFormula.atoms] at ha
  obtain ⟨g, hg, hag⟩ := (mem_atoms_sum a _).mp ha
  obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hg
  simp only [PacketFormula.atoms, List.mem_singleton, List.nil_append, List.append_nil] at hag
  subst hag
  exact List.mem_ofFn.mpr ⟨l, rfl⟩

/-- The jets of the normalization formula at a point depend only on the jets of its logarithms. -/
private theorem normalization_jetEqAt {d : ℕ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    {L L' : Fin m → ComplexSpace d → ℂ} (ν : Fin m → ℝ) {x : ComplexSpace d} (hx : x ∈ U)
    (hL : ∀ l, ContDiffOn ℝ (⊤ : ℕ∞) (L l) U) (hL' : ∀ l, ContDiffOn ℝ (⊤ : ℕ∞) (L' l) U)
    (h : ∀ l, JetEqAt (L l) (L' l) x) :
    JetEqAt (fun y => Complex.exp (∑ l : Fin m, (ν l : ℂ) * Complex.exp (L l y)))
      (fun y => Complex.exp (∑ l : Fin m, (ν l : ℂ) * Complex.exp (L' l y))) x := by
  have hE : ∀ l, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Complex.exp (L l y)) U := fun l => (hL l).cexp
  have hE' : ∀ l, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Complex.exp (L' l y)) U :=
    fun l => (hL' l).cexp
  have hT : ∀ l, JetEqAt (fun y => (ν l : ℂ) * Complex.exp (L l y))
      (fun y => (ν l : ℂ) * Complex.exp (L' l y)) x := fun l =>
    jetEqAt_constMul hU (hE l) (hE' l) hx (ν l) (jetEqAt_exp hU (hL l) (hL' l) hx (h l))
  have hS : JetEqAt (fun y => ∑ l ∈ (Finset.univ : Finset (Fin m)), (ν l : ℂ) * Complex.exp (L l y))
      (fun y => ∑ l ∈ (Finset.univ : Finset (Fin m)), (ν l : ℂ) * Complex.exp (L' l y)) x :=
    jetEqAt_finsetSum hU Finset.univ hx (fun l _ => hT l)
      (fun l _ => contDiffOn_const.mul (hE l)) (fun l _ => contDiffOn_const.mul (hE' l))
  have hSc : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ∑ l : Fin m, (ν l : ℂ) * Complex.exp (L l y)) U :=
    ContDiffOn.sum fun l _ => contDiffOn_const.mul (hE l)
  have hSc' : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ∑ l : Fin m, (ν l : ℂ) * Complex.exp (L' l y)) U :=
    ContDiffOn.sum fun l _ => contDiffOn_const.mul (hE' l)
  exact jetEqAt_exp hU hSc hSc' hx hS

/-- Each logarithm of the band is an atom of the normalization formula. -/
private theorem logarithm_mem_normalization {C0 : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (ν : Space m) (l : Fin m) :
    (PacketAtom.logarithm sign j l : PacketAtom C0) ∈
      (PacketFormula.normalization sign j ν : PacketFormula C0).atoms := by
  simp only [PacketFormula.normalization, PacketFormula.atoms]
  refine (mem_atoms_sum _ _).mpr ⟨_, List.mem_ofFn.mpr ⟨l, rfl⟩, ?_⟩
  simp [PacketFormula.atoms]

/-- Local formula of the normalization of an evaluation whose logarithms have jets at a point
equal to those of smooth functions `Rf l` near it. -/
private theorem normalization_local_of_jets {C0 : PacketCore Tag F n b}
    {R' : PacketRequest m n k b} {T : PacketTest F n b R'} (E' : PacketEvaluation C0 T)
    (sign : Bool) (j : Fin m) (ν : Space m) {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain)
    (Rf : Fin m → ComplexSpace (n + k) → ℂ) (U : Set (ComplexSpace (n + k))) (hU : IsOpen U)
    (hxU : T.input z ∈ U) (hRc : ∀ l, ContDiffOn ℝ (⊤ : ℕ∞) (Rf l) U)
    (hJ : ∀ l w, (E'.logarithm sign j l).jet w z = complexIndependentJet w (Rf l) (T.input z)) :
    ∃ (W : Set (ComplexSpace (n + k))) (v : PacketAtom C0 → ComplexSpace (n + k) → ℂ),
      IsOpen W ∧ T.input z ∈ W ∧
      (∀ a ∈ (PacketFormula.normalization sign j ν : PacketFormula C0).atoms,
        ∃ r : a.function.Representative, a.function.tag r = (a.evaluation E').lift ∧
          W ⊆ a.function.domain r ∧ Set.EqOn (v a) (a.function.value r) W) ∧
      (∀ x ∈ W, (PacketFormula.normalization sign j ν : PacketFormula C0).RegularAt v x) ∧
      ∀ word, complexIndependentJet word
          ((PacketFormula.normalization sign j ν : PacketFormula C0).eval v) (T.input z) =
        complexIndependentJet word (fun y => Complex.exp (∑ l : Fin m,
          (ν l : ℂ) * Complex.exp (Rf l y))) (T.input z) := by
  classical
  let A : List (PacketAtom C0) := List.ofFn (fun l : Fin m => PacketAtom.logarithm sign j l)
  have hfA : ∀ a ∈ (PacketFormula.normalization sign j ν : PacketFormula C0).atoms, a ∈ A :=
    fun a ha => normalization_atom_mem sign j ν a ha
  have hatom : ∀ a ∈ A, ∃ r : a.function.Representative,
      T.input z ∈ a.function.domain r ∧ a.function.tag r = (a.evaluation E').lift ∧
      ∀ w, (a.evaluation E').jet w z = complexIndependentJet w (a.function.value r) (T.input z) := by
    intro a ha
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp ha
    exact liftedEvaluation_rep_at (E'.logarithm sign j l) hz
  choose r hr using hatom
  let dom : PacketAtom C0 → Set (ComplexSpace (n + k)) := fun a =>
    if h : a ∈ A then a.function.domain (r a h) else Set.univ
  let v : PacketAtom C0 → ComplexSpace (n + k) → ℂ := fun a =>
    if h : a ∈ A then a.function.value (r a h) else fun _ => 0
  let W : Set (ComplexSpace (n + k)) := ⋂ a ∈ A.toFinset, dom a
  have hdom_open : ∀ a, IsOpen (dom a) := by
    intro a
    dsimp only [dom]
    split_ifs
    · exact a.function.domain_open _
    · exact isOpen_univ
  have hW : IsOpen W := isOpen_biInter_finset fun a _ => hdom_open a
  have hxW : T.input z ∈ W := by
    refine Set.mem_iInter₂.mpr fun a ha => ?_
    have ha' : a ∈ A := List.mem_toFinset.mp ha
    simp only [dom, dif_pos ha']
    exact (hr a ha').1
  have hWdom : ∀ a (ha : a ∈ A), W ⊆ a.function.domain (r a ha) := by
    intro a ha x hx
    have hx' := Set.mem_iInter₂.mp hx a (List.mem_toFinset.mpr ha)
    simpa only [dom, dif_pos ha] using hx'
  have hvW : ∀ a (ha : a ∈ A), Set.EqOn (v a) (a.function.value (r a ha)) W := by
    intro a ha x _
    simp only [v, dif_pos ha]
  have hvcij : ∀ a (ha : a ∈ A) (w : List (ComplexDerivativeSlot (n + k))),
      complexIndependentJet w (v a) (T.input z) = (a.evaluation E').jet w z := by
    intro a ha w
    rw [(hr a ha).2.2 w]
    exact cIJ_congr_on_open hW (hvW a ha) w hxW
  have hcontr : ∀ a (ha : a ∈ A), ContDiffOn ℝ (⊤ : ℕ∞) (v a) (W ∩ U) := by
    intro a ha
    exact ((a.function.smooth (r a ha)).mono (fun x hx => hWdom a ha hx.1)).congr
      (fun x hx => hvW a ha hx.1)
  refine ⟨W, v, hW, hxW, ?_, ?_, ?_⟩
  · intro a ha
    exact ⟨r a (hfA a ha), (hr a (hfA a ha)).2.1, hWdom a (hfA a ha), hvW a (hfA a ha)⟩
  · intro x _
    simp [PacketFormula.normalization, PacketFormula.RegularAt, regular_sum]
  intro word
  have hxU' : T.input z ∈ W ∩ U := ⟨hxW, hxU⟩
  have hJl : ∀ l : Fin m, JetEqAt (v (PacketAtom.logarithm sign j l)) (Rf l) (T.input z) :=
    fun l w => by
      rw [hvcij _ (List.mem_ofFn.mpr ⟨l, rfl⟩) w]
      exact hJ l w
  have hfun : (PacketFormula.normalization sign j ν : PacketFormula C0).eval v =
      fun y => Complex.exp (∑ l : Fin m, (ν l : ℂ) * Complex.exp (v (.logarithm sign j l) y)) :=
    funext fun y => normalization_eval_eq v sign j ν y
  rw [hfun]
  exact normalization_jetEqAt (L := fun l y => v (PacketAtom.logarithm sign j l) y) (L' := Rf)
    (hW.inter hU) ν hxU' (fun l => hcontr _ (List.mem_ofFn.mpr ⟨l, rfl⟩))
    (fun l => (hRc l).mono Set.inter_subset_right) hJl word

/-- The retained-truncation composite formula `atom pA - ∑ exp(-a exp(log)) * atom (cA a)`. -/
private def compositeFormula {C0 : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (pA : PacketAtom C0) (cA : ℝ → PacketAtom C0) (terms : List ℝ) : PacketFormula C0 :=
  PacketFormula.sub (.atom pA) (PacketFormula.sum (terms.map (fun a : ℝ => .mul
    (.exp (.mul (.constant (-(a : ℂ))) (.exp (.atom (.logarithm sign j j)))))
    (.atom (cA a)))))

/-- Evaluation of the composite formula is the parent minus the weighted children. -/
private theorem compositeFormula_eval_eq {C0 : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (pA : PacketAtom C0) (cA : ℝ → PacketAtom C0) (terms : List ℝ)
    (v : PacketAtom C0 → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (compositeFormula sign j pA cA terms).eval v x = v pA x -
      ((terms.map fun (a : ℝ) => Complex.exp (-(a : ℂ) * Complex.exp (v (.logarithm sign j j) x)) *
          v (cA a) x).sum) := by
  simp only [compositeFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.eval,
    packetFormula_eval_sum, List.map_map, Function.comp_def, neg_one_mul, sub_eq_add_neg]

/-- The atoms of the composite formula are the parent, the logarithm and the children. -/
private theorem compositeFormula_atoms_mem {C0 : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (pA : PacketAtom C0) (cA : ℝ → PacketAtom C0) (terms : List ℝ) (a : PacketAtom C0)
    (ha : a ∈ (compositeFormula sign j pA cA terms).atoms) :
    a = pA ∨ a = .logarithm sign j j ∨ ∃ c ∈ terms, a = cA c := by
  have hs : a ∈ (PacketFormula.atom pA).atoms ++ (PacketFormula.sum (terms.map (fun c : ℝ =>
      PacketFormula.mul (.exp (.mul (.constant (-(c : ℂ))) (.exp (.atom (.logarithm sign j j)))))
        (.atom (cA c))))).atoms := by
    have h := ha
    unfold compositeFormula PacketFormula.sub PacketFormula.neg at h
    simpa [PacketFormula.atoms] using h
  rcases List.mem_append.mp hs with h1 | h2
  · exact Or.inl (by simpa [PacketFormula.atoms] using h1)
  · obtain ⟨g, hg, hag⟩ := (mem_atoms_sum a _).mp h2
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
    have h3 : a = .logarithm sign j j ∨ a = cA c := by simpa [PacketFormula.atoms] using hag
    rcases h3 with h3 | h3
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr ⟨c, hc, h3⟩)

/-- The regularity of the composite formula is unconditional. -/
private theorem compositeFormula_regular {C0 : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (pA : PacketAtom C0) (cA : ℝ → PacketAtom C0) (terms : List ℝ)
    (v : PacketAtom C0 → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (compositeFormula sign j pA cA terms).RegularAt v x := by
  simp [compositeFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.RegularAt,
    regular_sum]

/-- Local formula of a composite transition formula `pA - ∑ exp(-a exp(log)) cA a` of an
evaluation, when the parent, logarithm and children have jets at a point equal to those of a
composite of smooth functions near it. -/
private theorem composite_local_of_jets {C0 : PacketCore Tag F n b} {R' : PacketRequest m n k b}
    {T : PacketTest F n b R'} (E' : PacketEvaluation C0 T) (sign : Bool) (j : Fin m)
    (pA : PacketAtom C0) (cA : ℝ → PacketAtom C0) (terms : Finset ℝ)
    (hparent : (T.geometry.room sign j).fringe ⊆ pA.domain E')
    (hchild : ∀ c ∈ terms, (T.geometry.room sign j).fringe ⊆ (cA c).domain E')
    {z : ℂ} (hz : z ∈ (T.geometry.room sign j).fringe)
    (Pf Rf : ComplexSpace (n + k) → ℂ) (Cf : ℝ → ComplexSpace (n + k) → ℂ)
    (U : Set (ComplexSpace (n + k))) (hU : IsOpen U) (hxU : T.input z ∈ U)
    (hPc : ContDiffOn ℝ (⊤ : ℕ∞) Pf U) (hRc : ContDiffOn ℝ (⊤ : ℕ∞) Rf U)
    (hCc : ∀ c ∈ terms, ContDiffOn ℝ (⊤ : ℕ∞) (Cf c) U)
    (hpar : ∀ w, (pA.evaluation E').jet w z = complexIndependentJet w Pf (T.input z))
    (hlog : ∀ w, (E'.logarithm sign j j).jet w z = complexIndependentJet w Rf (T.input z))
    (hchl : ∀ c ∈ terms, ∀ w, ((cA c).evaluation E').jet w z =
      complexIndependentJet w (Cf c) (T.input z)) :
    ∃ (W : Set (ComplexSpace (n + k))) (v : PacketAtom C0 → ComplexSpace (n + k) → ℂ),
      IsOpen W ∧ T.input z ∈ W ∧
      (∀ a ∈ (compositeFormula sign j pA cA terms.toList).atoms,
        ∃ r : a.function.Representative, a.function.tag r = (a.evaluation E').lift ∧
          W ⊆ a.function.domain r ∧ Set.EqOn (v a) (a.function.value r) W) ∧
      (∀ x ∈ W, (compositeFormula sign j pA cA terms.toList).RegularAt v x) ∧
      ∀ word, complexIndependentJet word
          ((compositeFormula sign j pA cA terms.toList).eval v) (T.input z) =
        complexIndependentJet word (transitionComposite Pf Cf Rf terms) (T.input z) := by
  classical
  -- the chosen atoms: the parent, the logarithm and the children
  let A : List (PacketAtom C0) := pA :: PacketAtom.logarithm sign j j ::
    terms.toList.map cA
  have hfA : ∀ a ∈ (compositeFormula sign j pA cA terms.toList).atoms, a ∈ A := by
    intro a ha
    rcases compositeFormula_atoms_mem sign j pA cA terms.toList a ha with rfl | rfl | ⟨c, hc, rfl⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hc))
  have hatom : ∀ a ∈ A, ∃ r : a.function.Representative,
      T.input z ∈ a.function.domain r ∧ a.function.tag r = (a.evaluation E').lift ∧
      ∀ word, (a.evaluation E').jet word z =
        complexIndependentJet word (a.function.value r) (T.input z) := by
    intro a ha
    have hza : z ∈ a.domain E' := by
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hparent hz
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hz.1
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
      exact hchild c (Finset.mem_toList.mp hc) hz
    exact liftedEvaluation_rep_at (a.evaluation E') hza
  choose r hr using hatom
  let dom : PacketAtom C0 → Set (ComplexSpace (n + k)) := fun a =>
    if h : a ∈ A then a.function.domain (r a h) else Set.univ
  let v : PacketAtom C0 → ComplexSpace (n + k) → ℂ := fun a =>
    if h : a ∈ A then a.function.value (r a h) else fun _ => 0
  let W : Set (ComplexSpace (n + k)) := ⋂ a ∈ A.toFinset, dom a
  have hdom_open : ∀ a, IsOpen (dom a) := by
    intro a
    dsimp only [dom]
    split_ifs
    · exact a.function.domain_open _
    · exact isOpen_univ
  have hW : IsOpen W := isOpen_biInter_finset fun a _ => hdom_open a
  have hxW : T.input z ∈ W := by
    refine Set.mem_iInter₂.mpr fun a ha => ?_
    have ha' : a ∈ A := List.mem_toFinset.mp ha
    simp only [dom, dif_pos ha']
    exact (hr a ha').1
  have hWdom : ∀ a (ha : a ∈ A), W ⊆ a.function.domain (r a ha) := by
    intro a ha x hx
    have hx' := Set.mem_iInter₂.mp hx a (List.mem_toFinset.mpr ha)
    simpa only [dom, dif_pos ha] using hx'
  have hvW : ∀ a (ha : a ∈ A), Set.EqOn (v a) (a.function.value (r a ha)) W := by
    intro a ha x _
    simp only [v, dif_pos ha]
  have hvcij : ∀ a (ha : a ∈ A) (w : List (ComplexDerivativeSlot (n + k))),
      complexIndependentJet w (v a) (T.input z) = (a.evaluation E').jet w z := by
    intro a ha w
    rw [(hr a ha).2.2 w]
    exact cIJ_congr_on_open hW (hvW a ha) w hxW
  have hmemP : pA ∈ A := List.mem_cons_self
  have hmemL : PacketAtom.logarithm sign j j ∈ A := List.mem_cons_of_mem _ List.mem_cons_self
  have hmemC : ∀ c ∈ terms, cA c ∈ A := fun c hc =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (Finset.mem_toList.mpr hc)))
  have hcontr : ∀ a (ha : a ∈ A), ContDiffOn ℝ (⊤ : ℕ∞) (v a) (W ∩ U) := by
    intro a ha
    exact ((a.function.smooth (r a ha)).mono (fun x hx => hWdom a ha hx.1)).congr
      (fun x hx => hvW a ha hx.1)
  refine ⟨W, v, hW, hxW, ?_, ?_, ?_⟩
  · intro a ha
    exact ⟨r a (hfA a ha), (hr a (hfA a ha)).2.1, hWdom a (hfA a ha), hvW a (hfA a ha)⟩
  · intro x _
    exact compositeFormula_regular sign j pA cA terms.toList v x
  intro word
  have hxU' : T.input z ∈ W ∩ U := ⟨hxW, hxU⟩
  have hU' : IsOpen (W ∩ U) := hW.inter hU
  have hJp : JetEqAt (v pA) Pf (T.input z) :=
    fun w => by rw [hvcij _ hmemP w]; exact hpar w
  have hJL : JetEqAt (v (PacketAtom.logarithm sign j j)) Rf (T.input z) :=
    fun w => by rw [hvcij _ hmemL w]; exact hlog w
  have hJC : ∀ c ∈ terms, JetEqAt (fun y => v (cA c) y) (Cf c) (T.input z) := fun c hc w => by
    show complexIndependentJet w (v (cA c)) _ = _
    rw [hvcij _ (hmemC c hc) w]
    exact hchl c hc w
  have hVpc := hcontr _ hmemP
  have hVLc := hcontr _ hmemL
  have hVCc : ∀ c ∈ terms, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => v (cA c) y) (W ∩ U) := fun c hc =>
    hcontr _ (hmemC c hc)
  have hcomp := jetEqAt_transitionComposite (p := v pA) (p' := Pf)
    (r := v (PacketAtom.logarithm sign j j)) (r' := Rf)
    (cs := fun c y => v (cA c) y) (cs' := Cf)
    (terms := terms) hU' hVpc (hPc.mono Set.inter_subset_right) hVLc
    (hRc.mono Set.inter_subset_right) hVCc (fun c hc => (hCc c hc).mono Set.inter_subset_right)
    hxU' hJp hJL hJC
  have hfe : (compositeFormula sign j pA cA terms.toList).eval v =
      transitionComposite (v pA) (fun c y => v (cA c) y) (v (PacketAtom.logarithm sign j j)) terms := by
    funext y
    rw [compositeFormula_eval_eq]
    simp only [transitionComposite]
    congr 1
    exact Finset.sum_map_toList _ _
  rw [hfe]
  exact hcomp word

/-- The parent, the logarithm and a child are atoms of the composite formula. -/
private theorem compositeFormula_mem_parent {C0 : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (pA : PacketAtom C0) (cA : ℝ → PacketAtom C0) (terms : List ℝ) :
    pA ∈ (compositeFormula sign j pA cA terms).atoms := by
  unfold compositeFormula PacketFormula.sub PacketFormula.neg
  simp [PacketFormula.atoms]

private theorem compositeFormula_mem_log {C0 : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (pA : PacketAtom C0) (cA : ℝ → PacketAtom C0) (terms : List ℝ) (c : ℝ) (hc : c ∈ terms) :
    (PacketAtom.logarithm sign j j : PacketAtom C0) ∈
      (compositeFormula sign j pA cA terms).atoms := by
  unfold compositeFormula PacketFormula.sub PacketFormula.neg
  refine List.mem_append_right _ ?_
  refine (mem_atoms_sum _ _).mpr ⟨_, List.mem_map_of_mem hc, ?_⟩
  simp [PacketFormula.atoms]

private theorem compositeFormula_mem_child {C0 : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (pA : PacketAtom C0) (cA : ℝ → PacketAtom C0) (terms : List ℝ) (c : ℝ) (hc : c ∈ terms) :
    cA c ∈ (compositeFormula sign j pA cA terms).atoms := by
  unfold compositeFormula PacketFormula.sub PacketFormula.neg
  refine List.mem_append_right _ ?_
  refine (mem_atoms_sum _ _).mpr ⟨_, List.mem_map_of_mem hc, ?_⟩
  simp [PacketFormula.atoms]

/-- The composite formula's evaluation is the composite of its valuations. -/
private theorem compositeFormula_eval_transitionComposite {C0 : PacketCore Tag F n b}
    (sign : Bool) (j : Fin m) (pA : PacketAtom C0) (cA : ℝ → PacketAtom C0) (terms : Finset ℝ)
    (v : PacketAtom C0 → ComplexSpace (n + k) → ℂ) :
    (compositeFormula sign j pA cA terms.toList).eval v =
      transitionComposite (v pA) (fun c y => v (cA c) y)
        (v (PacketAtom.logarithm sign j j)) terms := by
  funext y
  rw [compositeFormula_eval_eq]
  simp only [transitionComposite]
  congr 1
  exact Finset.sum_map_toList _ _

/-- The output evaluation has the packet evaluation's background raw domains, at every label. -/
private theorem derivOutputBackgroundRawDomain_eq {C : PacketCore Tag F n b} {D : PacketData C}
    (hm : 0 < m) {g : Bool → LiftedFunction Tag (n + k)}
    (T' : PacketTailCore C D ⟨0, hm⟩ 0 g) (core : PacketCore Tag F n b)
    (hcut : core.Cutoff = C.Cutoff)
    (ev : PreparedOverlayEvaluate C core (rootPrepare hm T') (rootPrepare_refines hm T'))
    (hspec : DerivEvaluateSpec hm T' core hcut ev)
    {ι : Type} {R O : PacketRequest m n k b} (hPO : (rootPrepare hm T' R).Refines O)
    (A_base : ControlledPacketTests F b O ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i)) (i : ι) (l : Fin m) (sign : Bool)
    (α : PacketLabel m) :
    (preparedOverlayEvaluation (rootPrepare hm T') (rootPrepare_refines hm T') ev hPO
        (E_base i)).backgroundRawDomain l sign α =
      (E_base i).backgroundRawDomain l sign α :=
  (hspec.2.2.1 R O hPO (A_base.test i) (E_base i) l sign α).1

/-- Two lifted evaluations with the same jets on an open set have the same lifted defect at each
point of that set. -/
private theorem liftedDefect_congr_room {Tag : Type} {d : ℕ} {g₁ g₂ : LiftedFunction Tag d}
    {D₁ D₂ : Set ℂ} {I₁ I₂ : ℂ → ComplexSpace d}
    (V₁ : LiftedEvaluation g₁ D₁ I₁) (V₂ : LiftedEvaluation g₂ D₂ I₂)
    (word : List (ComplexDerivativeSlot d)) (dir : DefectDirection d)
    (U : Set ℂ) (hU : IsOpen U) {z : ℂ} (hz : z ∈ U)
    (hjet : ∀ w, ∀ y ∈ U, V₁.jet w y = V₂.jet w y) :
    liftedDefect V₁ word dir z = liftedDefect V₂ word dir z := by
  cases dir with
  | independent j => simp only [liftedDefect, hjet _ z hz]
  | path =>
    simp only [liftedDefect]
    have hev : V₁.jet word =ᶠ[nhds z] V₂.jet word := by
      filter_upwards [hU.mem_nhds hz] with y hy using hjet word y hy
    rw [hev.fderiv_eq]

/-- Join costs are nonnegative at every point of a band room, for every band `l`. -/
private theorem joinCost_nonneg_on_room {W : PacketRequest m n k b} (T : PacketTest F n b W)
    (sign : Bool) (j l : Fin m) {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) :
    0 ≤ T.path.joinCost l z.re := by
  have hstart : (T.geometry.room sign j).start < z.re := hz.1
  have hlog := T.geometry.reference_positive sign j l z.re hstart
  have hrate := (T.geometry.real_rate_bounds sign j l z.re hstart).1
  have hrate_pos : 0 < T.path.rate l z.re :=
    lt_of_lt_of_le (div_pos (lt_trans zero_lt_one hlog) T.geometry.constant_positive) hrate
  exact (div_pos (Real.exp_pos _) hrate_pos).le

/-- The sum of an absolute value and a logarithmic size is nonnegative. -/
private theorem abs_add_logPlusNorm_nonneg (a : ℝ) (x : ℂ) : 0 ≤ |a| + logPlusNorm x :=
  add_nonneg (abs_nonneg a) (Real.log_nonneg (le_max_left _ _))

/-- A cutoff mechanism of the derivative core is the transport of a cutoff mechanism of the packet,
with its rule cast back along the cutoff identification. -/
private theorem sourceMechanismCast_cutoff {C : PacketCore Tag F n b}
    (core : PacketCore Tag F n b) (hcut : core.Cutoff = C.Cutoff) {j : Fin m}
    (mec : SourceMechanism C j) {c : core.Cutoff}
    (h : ∃ r hr hd hl cos hc, sourceMechanismCast core hcut mec =
      SourceMechanism.cutoff c r hr hd hl cos hc) :
    ∃ r' hr' hd' hl' cos' hc',
      mec = SourceMechanism.cutoff (cast hcut c) r' hr' hd' hl' cos' hc' := by
  obtain ⟨r, hr, hd, hl, cos, hc, hmech⟩ := h
  cases mec with
  | cutoff rule node earlier dependent child_later cosineNode later =>
      dsimp only [sourceMechanismCast] at hmech
      cases hmech
      exact ⟨_, _, _, _, _, _, by rw [cast_cast_symm]⟩
  | join node earlier =>
      dsimp only [sourceMechanismCast] at hmech
      cases hmech

/-- The output loss bound `M (a U) + (M lc + lo)` dominates the packet bound `a U + lc` whenever the
latter is nonnegative, with `1 ≤ M` and `0 ≤ lo`. -/
private theorem loss_scaled_le {a U lc lo M : ℝ} (hX : 0 ≤ a * U + lc) (hlo : 0 ≤ lo)
    (hM : 1 ≤ M) : a * U + lc ≤ M * (a * U) + (M * lc + lo) := by
  nlinarith [mul_nonneg hX (sub_nonneg.2 hM)]

/-- The tail bound `lf (a U + lc) + lo` is dominated by the output bound when `lf ≤ M`. -/
private theorem loss_tail_le {a U lc lo lf M : ℝ} (hX : 0 ≤ a * U + lc) (hlo : 0 ≤ lo)
    (hlf : lf ≤ M) (hM : 1 ≤ M) :
    lf * (a * U + lc) + lo ≤ M * (a * U) + (M * lc + lo) := by
  nlinarith [mul_le_mul_of_nonneg_right hlf hX, mul_nonneg hX (sub_nonneg.2 hM)]

/-- Identification of a mechanism retains both its join index and its
cutoff classification. Source: 03-separation.tex:174–205 and 04-calculus.tex:407–429. -/
private theorem derivativeMechanism_eq {C : PacketCore Tag F n b} {j l : Fin m}
    {M : SourceMechanism C j} {N : SourceMechanism C l}
    (hj : l = j) (hm : HEq M N) :
    N.joinIndex = M.joinIndex ∧
      ∀ c : C.Cutoff, (∃ r hr hd hl co hc, M = SourceMechanism.cutoff c r hr hd hl co hc) →
        ∃ r hr hd hl co hc, N = SourceMechanism.cutoff c r hr hd hl co hc := by
  subst j
  rw [eq_of_heq hm]
  exact ⟨rfl, fun _ h => h⟩

/-- Only the cutoff type changes in the derivative field.
Source: 04-calculus.tex:356–402,407–415. -/
private theorem derivativeMechanism_heq {C : PacketCore Tag F n b} {j l : Fin m}
    (core : PacketCore Tag F n b) (hcut : core.Cutoff = C.Cutoff)
    {M : SourceMechanism C j} {N : SourceMechanism C l}
    (hj : l = j) (hm : HEq M N) :
    HEq (sourceMechanismCast core hcut M) (derivativeSourceMechanismCast core hcut N) := by
  subst j
  rw [eq_of_heq hm]
  cases N <;> exact HEq.rfl

set_option maxHeartbeats 20000000 in
/-- Build fixed derivative sources from the supplied full tail bounds.
The same choice retains its full origins whenever those bounds retain factors.
Source: 03-separation.tex:174–204; 04-calculus.tex:356–402,407–489. -/
theorem derivFixedSourceData_of_tailBounds {C : PacketCore Tag F n b} {D : PacketData C} (hm : 0 < m)
    {g : Bool → LiftedFunction Tag (n + k)} (T' : PacketTailCore C D ⟨0, hm⟩ 0 g)
    (core : PacketCore Tag F n b) (htree : core.tree = T'.atlas.tree)
    (hcut : core.Cutoff = C.Cutoff)
    (hbatlas : core.backgroundAtlas = C.backgroundAtlas) (hbackground : core.background = C.background)
    (hlog : core.logarithm = C.logarithm) (hcutoff : ∀ c, core.cutoff c = C.cutoff (cast hcut c))
    (ev : PreparedOverlayEvaluate C core (rootPrepare hm T') (rootPrepare_refines hm T'))
    (hspec : DerivEvaluateSpec hm T' core hcut ev) (hdom : DerivEvaluateDomains hm T' core ev)
    (hfringe : FringeCovered hm T') (stable : TailBackstepStable T')
    {R O : PacketRequest m n k b} (hPO : (rootPrepare hm T' R).Refines O)
    (ι : Type) (A_base : ControlledPacketTests F b O ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B : DifferentiatedPacketBounds A_base E_base)
    (K : ℝ)
    (hgrowth : PacketLabelGrowth A_base E_base
      (T'.demand (derivativeWindow R O) (rootTailRequest hm _)) K)
    (hside : T'.sideNeed (derivativeWindow R O) K ≤ R.minimumSideWeight)
    (TB : Hilbert16.OwningSymbols.TailBoundsOn
      (tailRequested (⟨0, hm⟩ : Fin m) 0 (derivativeWindow R O)) T'.atlas A_base E_base B
      (fun i => T'.evaluate (derivativeWindow R O) (rootTailRequest hm (derivativeWindow R O)) O
        (derivativeWindow_demand hm T' stable hPO) (A_base.test i) (E_base i)))
    {factor : ℝ} (payment : TailSourceFactorOutput B TB.toTailLabelBoundsOn factor)
    (hTBtrunc : ∀ t ht, (TB.transition t ht).truncation =
      sourcePrefixTruncation T'.atlas.tree t.sign t.band t.prefixValues t.budget) :
    ∃ W : DerivFixedSourceOutput ((rootPrepare_refines hm T' R).trans hPO)
      A_base E_base B core hcut
      (fun i => preparedOverlayEvaluation (rootPrepare hm T')
        (rootPrepare_refines hm T') ev hPO (E_base i)),
      W.uniform.joinPrecision = B.joinPrecision ∧
        W.uniform.sourcePrecision = min B.sourcePrecision TB.sourcePrecision ∧
        B.joinReserve ≤ W.fixed.joinReserve ∧
        ∀ theta : ℝ, TailSourceFactorOutput B TB.toTailLabelBoundsOn theta →
          DerivativeUniformSourceFactors B core hcut W.uniform (min 1 theta) := by
  classical
  have hW₀ := derivativeWindow_demand hm T' stable hPO
  obtain ⟨reserve, hreserve, hres1, hjoins⟩ := payment.reserve_dominates
  have back : R.backstep ≤ O.backstep :=
    ((rootPrepare_refines hm T' R).trans hPO).2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨HF, hHF, fringes⟩ := hfringe (derivativeWindow R O) (rootTailRequest hm _)
    (guardedPart_guarded (R.withBackstep O.backstep back)) O hW₀ ι A_base E_base B K hgrowth hside
  -- the output request, its refinement of `O`, and the output evaluations
  have hRO : R.Refines O := (rootPrepare_refines hm T' R).trans hPO
  have hOv : (R.overlay O).Refines O := PacketRequest.overlay_refines_right hRO
  have rooms (i : ι) (sign : Bool) (j : Fin m) :
      ((A_base.weaken hOv rfl).test i).geometry.room sign j =
        (A_base.test i).geometry.room sign j :=
    (A_base.test i).weaken_room_of_backstep hOv rfl sign j
  have orig (i : ι) := (A_base.test i).ownerRegion_weaken_subset hOv
  have keep (i : ι) (s : Bool) (j : Fin m) (r : PacketRegion) :
      (A_base.test i).ownerRegion s j r ⊆ ((A_base.test i).weaken hOv).ownerRegion s j r := by
    cases r <;> simp only [PacketTest.ownerRegion,
      (A_base.test i).weaken_room_of_backstep hOv rfl] <;> exact Set.Subset.rfl
  have tailDemand (i : ι) {s : Bool} {x : PacketLabel m} {z : ℂ}
      (used : ((A_base.test i).weaken hOv).MainDemandAt (R.overlay O) s x z) :
      ((A_base.test i).weaken hOv).MainDemandAt
        (tailRequested ⟨0, hm⟩ 0 (derivativeWindow R O)) s x z :=
    PacketTest.mainDemandAt_mono (keep i)
      (derivativeTail_used hm (R := R) O (T := A_base.test i)
        (PacketTest.mainDemandAt_mono (orig i) used))
  have hlab : R.labels ⊆ O.labels := hRO.1
  have hder : R.derivatives ⊆ O.derivatives := hRO.2.2.1
  have huse : ∀ u ∈ R.domainUses, u ∈ O.domainUses := hRO.2.2.2.1
  have htr : ∀ t ∈ R.transitions, t ∈ O.transitions := hRO.2.2.2.2.2.2.1
  -- the common threshold: the tail's comparisons followed by the packet's
  let H : RateThreshold m := ⟨(TB.threshold.comparisons ++ B.threshold.comparisons) ++
    (TB.transitionThreshold.comparisons ++ HF.comparisons)⟩
  have hReadyTB : ∀ {Pth : FreePath F} {u : ℝ}, H.Ready Pth u → TB.threshold.Ready Pth u :=
    fun h e he => h e (List.mem_append_left _ (List.mem_append_left _ he))
  have hReadyB : ∀ {Pth : FreePath F} {u : ℝ}, H.Ready Pth u → B.threshold.Ready Pth u :=
    fun h e he => h e (List.mem_append_left _ (List.mem_append_right _ he))
  have hReadyTr : ∀ {Pth : FreePath F} {u : ℝ}, H.Ready Pth u →
      TB.transitionThreshold.Ready Pth u :=
    fun h e he => h e (List.mem_append_right _ (List.mem_append_left _ he))
  have hReadyF : ∀ {Pth : FreePath F} {u : ℝ}, H.Ready Pth u → HF.Ready Pth u :=
    fun h e he => h e (List.mem_append_right _ (List.mem_append_right _ he))
  have hH : ∀ e ∈ H.comparisons, ∃ t ∈ A_base.threshold.comparisons, e.1 = t.1 := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact (List.mem_append.mp he).elim (TB.threshold_expressions e) (B.threshold_expressions e)
    · exact (List.mem_append.mp he).elim (TB.transitionThreshold_expressions e) (hHF e)
  have htailMem : ∀ {sign : Bool} {j : Fin m} {α : Space j.val},
      R.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      (tailRequested (⟨0, hm⟩ : Fin m) 0 (derivativeWindow R O)).RequestedMainLabel
        sign ⟨j.castSucc, α⟩ :=
    fun h => derivativeTail_requested hm O h
  -- the source decompositions of the requested objects of the core, with their numeric bounds
  have hsrc : ∀ (i : ι) (sign : Bool) (j : Fin m) (a' : PacketAtom core)
      (ha' : RequestedSourceObject (R.overlay O) sign j a') (word : List (ComplexDerivativeSlot (n + k)))
      (hw : word ∈ (R.overlay O).derivatives) (direction : DefectDirection (n + k)),
      ∃ D : SourceDecomposition (preparedOverlayEvaluation (rootPrepare hm T') (rootPrepare_refines hm T') ev hPO
          (E_base i)) sign j a' word direction H,
        (D.count ≤ max B.sourceCount TB.sourceCount ∧
        (∀ q, min B.sourcePrecision TB.sourcePrecision ≤ (D.source q).precision) ∧
        (∀ q, (D.source q).prefactor ≤ max B.constant (max TB.constant TB.transitionConstant)) ∧
        (∀ q, min B.sourcePrecision TB.sourcePrecision ≤ (D.source q).costLower) ∧
        (∀ q, (D.source q).mechanism.joinIndex = none →
          ∃ s : PacketSourceIndex B.toUniformPacketBounds, s.term.mechanism.joinIndex = none ∧
            s.member = i ∧ s.sign = sign ∧ s.band = j ∧
            ∀ z ∈ ((A_base.test i).geometry.room sign j).domain, H.Ready (A_base.test i).path z.re →
              (D.source q).value z ≠ 0 → z ∈ s.active ∧ (D.source q).cost z = s.term.cost z) ∧
        (∀ q (c : core.Cutoff), (∃ r hr hd hl cos hc,
            (D.source q).mechanism = SourceMechanism.cutoff c r hr hd hl cos hc) →
          ∃ s : PacketSourceIndex B.toUniformPacketBounds,
            (∃ r' hr' hd' hl' cos' hc', s.term.mechanism =
              SourceMechanism.cutoff (cast hcut c) r' hr' hd' hl' cos' hc') ∧
            s.member = i ∧ s.sign = sign ∧ s.band = j ∧
            ∀ z ∈ ((A_base.test i).geometry.room sign j).domain, H.Ready (A_base.test i).path z.re →
              (D.source q).value z ≠ 0 → z ∈ s.active ∧ (D.source q).cost z = s.term.cost z) ∧
        (∀ q (j' : Fin m), (D.source q).mechanism.joinIndex = some j' →
          ∃ s : PacketSourceIndex B.toUniformPacketBounds, s.term.mechanism.joinIndex = some j' ∧
            s.member = i ∧ s.sign = sign ∧ s.band = j ∧
            (∀ z ∈ ((A_base.test i).geometry.room sign j).domain, H.Ready (A_base.test i).path z.re →
              (D.source q).value z ≠ 0 → z ∈ s.active) ∧
            B.joinReserve * (s.term.precision * s.term.costLower) ≤
              reserve * ((D.source q).precision * (D.source q).costLower))) ∧
        (∀ theta : ℝ, TailSourceFactorOutput B TB.toTailLabelBoundsOn theta →
          ∀ q, DerivativeSourceOrigin B core hcut i sign j (D.source q) (min 1 theta)) := by
    intro i sign j a' ha' word hw direction
    have hRO := PacketRequest.overlay_refines_right ((rootPrepare_refines hm T' R).trans hPO)
    rcases ha' with ⟨α, rfl, hl⟩ | ⟨l, rfl⟩ | ⟨l, α, rfl, hl⟩
    · -- raw requested objects: the derivative tail's decomposition, transported to the core
      let TS := TB.sources i sign j α (htailMem hl) word hw direction
      let paid := derivativeTerm_paid payment i sign j α (htailMem hl) word hw direction
      let S := tailRequested (⟨0, hm⟩ : Fin m) 0 (derivativeWindow R O)
      let L := T'.evaluate (derivativeWindow R O) (rootTailRequest hm _) O hW₀
        (A_base.test i) (E_base i)
      let out := preparedOverlayEvaluation (rootPrepare hm T') (rootPrepare_refines hm T')
        ev hPO (E_base i)
      have region : ((A_base.test i).weaken hRO).sourceRegion H sign j
          (PacketAtom.raw (C := core) sign ⟨j.castSucc, α⟩) ⊆
          ((A_base.test i).onTail S L.room).mainRegion S TB.threshold sign j α := by
        intro z hz
        exact ⟨⟨hz.1.1, hz.1.2.1, hReadyTB hz.1.2.2⟩,
          tailDemand i hz.2⟩
      have outmem {z : ℂ} (hz : z ∈ ((A_base.test i).onTail S L.room).mainRegion S
          TB.threshold sign j α) : z ∈ out.domain sign ⟨j.castSucc, α⟩ := by
        unfold out
        rw [derivOutput_domain_eq hm T' core ev hdom stable hPO A_base E_base i sign _]
        exact TS.domain hz
      refine ⟨{
          count := TS.count
          source := fun q => packetSourceTransport core hcut hRO rfl
            (fun l sign α => derivOutputBackgroundRawDomain_eq hm T' core hcut ev hspec hPO
              A_base E_base i l sign α)
            (fun sign j l word z => derivOutputBackground_jet_eq hm T' core hcut ev hspec hPO
              A_base E_base i sign j l word z)
            (fun c => (hspec.2.2.2.2 R O hPO (A_base.test i) (E_base i) c).1)
            (fun c word z => (hspec.2.2.2.2 R O hPO (A_base.test i) (E_base i)
              c).2 word z)
            (fun u hu => hReadyTB hu) (derivativeTerm TS q (paid q))
          atom_domain := fun _ hz => outmem (region hz)
          exact_sum := by
            intro z hz
            have hzL := region hz
            have hdef := liftedDefect_congr_room
              (out.raw sign ⟨j.castSucc, α⟩) (L.raw sign ⟨j.castSucc, α⟩)
              word direction _ (out.domain_open sign ⟨j.castSucc, α⟩) (outmem hzL)
              (fun w y hy => derivOutputRaw_jet_label hm T' core hcut ev hspec hdom stable hPO
                A_base E_base i sign ⟨j.castSucc, α⟩ w y hy)
            refine hdef.trans ((TS.exact_sum z hzL).trans ?_)
            exact Finset.sum_congr rfl fun q _ => (derivativeTerm_value TS q (paid q) hzL).symm
          root_count := TS.root_count }, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · exact (TB.source_count i sign j α (htailMem hl) word hw direction).trans (le_max_right _ _)
      · intro q
        exact (min_le_right _ _).trans (TB.source_precision i sign j α (htailMem hl) word hw direction q)
      · intro q
        exact (TB.source_prefactor i sign j α (htailMem hl) word hw direction q).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      · intro q
        exact (min_le_right _ _).trans (TB.source_cost i sign j α (htailMem hl) word hw direction q)
      · intro q hq
        have hq' := (sourceMechanismCast_joinIndex core hcut (TS.source q).mechanism).symm.trans hq
        obtain ⟨s, hi, hs, hj, hmec, hcost, _, _, hact⟩ :=
          payment.sources_retained i sign j α (htailMem hl) word hw direction q
        exact ⟨s, (derivativeMechanism_eq hj hmec).1.trans hq', hi, hs, hj,
          fun z _ _ hv => ⟨hact (derivativeTerm_active TS q (paid q) hv), congrFun hcost z⟩⟩
      · intro q c hc
        obtain ⟨s, hi, hs, hj, hmec, hcost, _, _, hact⟩ :=
          payment.sources_retained i sign j α (htailMem hl) word hw direction q
        exact ⟨s, (derivativeMechanism_eq hj hmec).2 (cast hcut c)
          (sourceMechanismCast_cutoff core hcut (TS.source q).mechanism hc), hi, hs, hj,
          fun z _ _ hv => ⟨hact (derivativeTerm_active TS q (paid q) hv), congrFun hcost z⟩⟩
      · intro q j' hq
        have hq' := (sourceMechanismCast_joinIndex core hcut (TS.source q).mechanism).symm.trans hq
        obtain ⟨s, hj, hi, hs, hb, hact, hreserveQ⟩ :=
          hjoins i sign j α (htailMem hl) word hw direction q j' hq'
        exact ⟨s, hj, hi, hs, hb, fun _ _ _ hv => hact (derivativeTerm_active TS q (paid q) hv),
          hreserveQ⟩
      · intro theta hfactor q
        obtain ⟨s, hmem, hsign, hband, hmechanism, hcost, hprecision, hlower, hactive⟩ :=
          hfactor.sources_retained i sign j α (htailMem hl) word hw direction q
        refine ⟨s, hmem, hsign, hband, ?_, hcost, ?_, ?_, ?_⟩
        · exact derivativeMechanism_heq core hcut hband hmechanism
        · exact (mul_le_mul_of_nonneg_right (min_le_right 1 theta)
            s.term.precision_positive.le).trans hprecision
        · exact (mul_le_mul_of_nonneg_right (min_le_right 1 theta)
            s.term.costLower_positive.le).trans hlower
        · intro z hz hr hv
          exact hactive (derivativeTerm_active TS q (paid q) hv)
    · -- background requested objects: the base decomposition, transported to the core
      let used := (A_base.test i).sourceRegion B.threshold sign j (PacketAtom.background (C := C) sign j l)
      let selected := B.sources i sign j (PacketAtom.background sign j l) (Or.inr (Or.inl ⟨l, rfl⟩)) word (hder hw) direction
      have act (q : Fin selected.count) {z : ℂ}
          (hv : (sourceOnUse used (selected.source q)).value z ≠ 0) :=
        sourceOnUse_active used (selected.source q) hv
      refine ⟨sourceDecompositionTransport (a := PacketAtom.background sign j l)
        (a' := PacketAtom.background sign j l) core hcut hRO rfl
        (fun l sign α => derivOutputBackgroundRawDomain_eq hm T' core hcut ev hspec hPO
          A_base E_base i l sign α)
        (fun sign j l word z => derivOutputBackground_jet_eq hm T' core hcut ev hspec hPO
          A_base E_base i sign j l word z)
        (fun c => (hspec.2.2.2.2 R O hPO (A_base.test i) (E_base i) c).1)
        (fun c word z => (hspec.2.2.2.2 R O hPO (A_base.test i) (E_base i)
          c).2 word z)
        (fun u hu => hReadyB hu)
        (congrArg BandRoom.domain ((A_base.test i).weaken_room_of_backstep hOv rfl sign j))
        (fun word z _ => derivOutputBackground_jet_eq hm T' core hcut ev hspec hPO A_base E_base i
          sign j l word z)
        (fun _ hz => ⟨⟨orig i sign j .band hz.1.1, hz.1.2.1, hReadyB hz.1.2.2⟩, trivial⟩)
        (B.sources i sign j (PacketAtom.background sign j l)
          (Or.inr (Or.inl ⟨l, rfl⟩)) word (hder hw) direction), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · exact (B.source_count i sign j (PacketAtom.background sign j l)
          (Or.inr (Or.inl ⟨l, rfl⟩)) word (hder hw) direction).trans (le_max_left _ _)
      · intro q
        exact (min_le_left _ _).trans (B.source_precision i sign j (PacketAtom.background sign j l)
          (Or.inr (Or.inl ⟨l, rfl⟩)) word (hder hw) direction q)
      · intro q
        exact (B.source_prefactor i sign j (PacketAtom.background sign j l)
          (Or.inr (Or.inl ⟨l, rfl⟩)) word (hder hw) direction q).trans (le_max_left _ _)
      · intro q
        exact (min_le_left _ _).trans (B.source_cost_lower i sign j (PacketAtom.background sign j l)
          (Or.inr (Or.inl ⟨l, rfl⟩)) word (hder hw) direction q)
      · intro q hq
        have hq' := (sourceMechanismCast_joinIndex core hcut ((B.sources i sign j (PacketAtom.background sign j l) (Or.inr (Or.inl ⟨l, rfl⟩)) word (hder hw) direction).source q).mechanism).symm.trans hq
        exact ⟨⟨i, sign, j, PacketAtom.background sign j l, Or.inr (Or.inl ⟨l, rfl⟩), word, hder hw, direction, q⟩, hq', rfl, rfl, rfl,
          fun z hz hr hv => ⟨(act q hv), rfl⟩⟩
      · intro q c hc
        obtain ⟨r', hr', hd', hl', cos', hc', heq⟩ :=
          sourceMechanismCast_cutoff core hcut ((B.sources i sign j (PacketAtom.background sign j l) (Or.inr (Or.inl ⟨l, rfl⟩)) word (hder hw) direction).source q).mechanism hc
        exact ⟨⟨i, sign, j, PacketAtom.background sign j l, Or.inr (Or.inl ⟨l, rfl⟩), word, hder hw, direction, q⟩, ⟨r', hr', hd', hl', cos', hc', heq⟩, rfl, rfl, rfl,
          fun z hz hr hv => ⟨(act q hv), rfl⟩⟩
      · intro q j' hq
        have hq' := (sourceMechanismCast_joinIndex core hcut ((B.sources i sign j (PacketAtom.background sign j l) (Or.inr (Or.inl ⟨l, rfl⟩)) word (hder hw) direction).source q).mechanism).symm.trans hq
        refine ⟨⟨i, sign, j, PacketAtom.background sign j l, Or.inr (Or.inl ⟨l, rfl⟩), word, hder hw, direction, q⟩, hq', rfl, rfl, rfl,
          fun z hz hr hv => (act q hv), ?_⟩
        exact mul_le_mul_of_nonneg_right hreserve
          (mul_pos ((B.sources i sign j (PacketAtom.background sign j l) (Or.inr (Or.inl ⟨l, rfl⟩)) word (hder hw) direction).source q).precision_positive ((B.sources i sign j (PacketAtom.background sign j l) (Or.inr (Or.inl ⟨l, rfl⟩)) word (hder hw) direction).source q).costLower_positive).le
      · intro theta _ q
        let s : PacketSourceIndex B.toUniformPacketBounds :=
          ⟨i, sign, j, PacketAtom.background sign j l, Or.inr (Or.inl ⟨l, rfl⟩),
            word, hder hw, direction, q⟩
        refine ⟨s, rfl, rfl, rfl, HEq.rfl, rfl, ?_, ?_, ?_⟩
        · exact (mul_le_mul_of_nonneg_right (min_le_left 1 theta)
            s.term.precision_positive.le).trans_eq (one_mul _)
        · exact (mul_le_mul_of_nonneg_right (min_le_left 1 theta)
            s.term.costLower_positive.le).trans_eq (one_mul _)
        · intro z hz hr hv
          exact (act q hv)
    · -- background raw requested objects: the base decomposition, transported to the core
      have hreq : RequestedSourceObject (C := C) O sign j (PacketAtom.backgroundRaw l sign ⟨j.castSucc, α⟩) := by
        unfold RequestedSourceObject
        exact Or.inr (Or.inr ⟨l, α, rfl, requestedBackgroundLabel_of_larger huse hl⟩)
      let used := (A_base.test i).sourceRegion B.threshold sign j (PacketAtom.backgroundRaw (C := C) l sign ⟨j.castSucc, α⟩)
      let selected := B.sources i sign j (PacketAtom.backgroundRaw l sign ⟨j.castSucc, α⟩) (hreq) word (hder hw) direction
      have act (q : Fin selected.count) {z : ℂ}
          (hv : (sourceOnUse used (selected.source q)).value z ≠ 0) :=
        sourceOnUse_active used (selected.source q) hv
      refine ⟨sourceDecompositionTransport
        (a := PacketAtom.backgroundRaw l sign ⟨j.castSucc, α⟩)
        (a' := PacketAtom.backgroundRaw l sign ⟨j.castSucc, α⟩) core hcut hRO rfl
        (fun l sign α => derivOutputBackgroundRawDomain_eq hm T' core hcut ev hspec hPO
          A_base E_base i l sign α)
        (fun sign j l word z => derivOutputBackground_jet_eq hm T' core hcut ev hspec hPO
          A_base E_base i sign j l word z)
        (fun c => (hspec.2.2.2.2 R O hPO (A_base.test i) (E_base i) c).1)
        (fun c word z => (hspec.2.2.2.2 R O hPO (A_base.test i) (E_base i)
          c).2 word z)
        (fun u hu => hReadyB hu)
        (derivOutputBackgroundRawDomain_eq hm T' core hcut ev hspec hPO A_base E_base i l sign
          ⟨j.castSucc, α⟩)
        (fun word z _ => derivOutputBackgroundRaw_jet_eq hm T' core hcut ev hspec hPO A_base
          E_base i l sign ⟨j.castSucc, α⟩ word z)
        (fun _ hz => ⟨⟨orig i sign j .band hz.1.1, hz.1.2.1, hReadyB hz.1.2.2⟩,
          derivativeBackground_used (T := A_base.test i) hRO
            (PacketTest.backgroundDemandAt_mono (orig i) hz.2)⟩)
        (B.sources i sign j (PacketAtom.backgroundRaw l sign ⟨j.castSucc, α⟩) hreq word (hder hw)
          direction), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · exact (B.source_count i sign j _ hreq word (hder hw) direction).trans (le_max_left _ _)
      · intro q
        exact (min_le_left _ _).trans (B.source_precision i sign j _ hreq word (hder hw) direction q)
      · intro q
        exact (B.source_prefactor i sign j _ hreq word (hder hw) direction q).trans (le_max_left _ _)
      · intro q
        exact (min_le_left _ _).trans (B.source_cost_lower i sign j _ hreq word (hder hw) direction q)
      · intro q hq
        have hq' := (sourceMechanismCast_joinIndex core hcut ((B.sources i sign j (PacketAtom.backgroundRaw l sign ⟨j.castSucc, α⟩) hreq word (hder hw) direction).source q).mechanism).symm.trans hq
        exact ⟨⟨i, sign, j, PacketAtom.backgroundRaw l sign ⟨j.castSucc, α⟩, hreq, word, hder hw, direction, q⟩, hq', rfl, rfl, rfl,
          fun z hz hr hv => ⟨(act q hv), rfl⟩⟩
      · intro q c hc
        obtain ⟨r', hr', hd', hl', cos', hc', heq⟩ :=
          sourceMechanismCast_cutoff core hcut ((B.sources i sign j (PacketAtom.backgroundRaw l sign ⟨j.castSucc, α⟩) hreq word (hder hw) direction).source q).mechanism hc
        exact ⟨⟨i, sign, j, PacketAtom.backgroundRaw l sign ⟨j.castSucc, α⟩, hreq, word, hder hw, direction, q⟩, ⟨r', hr', hd', hl', cos', hc', heq⟩, rfl, rfl, rfl,
          fun z hz hr hv => ⟨(act q hv), rfl⟩⟩
      · intro q j' hq
        have hq' := (sourceMechanismCast_joinIndex core hcut ((B.sources i sign j (PacketAtom.backgroundRaw l sign ⟨j.castSucc, α⟩) hreq word (hder hw) direction).source q).mechanism).symm.trans hq
        refine ⟨⟨i, sign, j, PacketAtom.backgroundRaw l sign ⟨j.castSucc, α⟩, hreq, word, hder hw, direction, q⟩, hq', rfl, rfl, rfl,
          fun z hz hr hv => (act q hv), ?_⟩
        exact mul_le_mul_of_nonneg_right hreserve
          (mul_pos ((B.sources i sign j (PacketAtom.backgroundRaw l sign ⟨j.castSucc, α⟩) hreq word (hder hw) direction).source q).precision_positive ((B.sources i sign j (PacketAtom.backgroundRaw l sign ⟨j.castSucc, α⟩) hreq word (hder hw) direction).source q).costLower_positive).le
      · intro theta _ q
        let s : PacketSourceIndex B.toUniformPacketBounds :=
          ⟨i, sign, j, PacketAtom.backgroundRaw l sign ⟨j.castSucc, α⟩, hreq,
            word, hder hw, direction, q⟩
        refine ⟨s, rfl, rfl, rfl, HEq.rfl, rfl, ?_, ?_, ?_⟩
        · exact (mul_le_mul_of_nonneg_right (min_le_left 1 theta)
            s.term.precision_positive.le).trans_eq (one_mul _)
        · exact (mul_le_mul_of_nonneg_right (min_le_left 1 theta)
            s.term.costLower_positive.le).trans_eq (one_mul _)
        · intro z hz hr hv
          exact (act q hv)
  -- Retain both specifications of the same chosen decompositions.
  choose Dsrc hDsrc_all using hsrc
  have hDsrc := fun i sign j a' ha' word hw direction =>
    (hDsrc_all i sign j a' ha' word hw direction).1
  have hOrigins := fun i sign j a' ha' word hw direction =>
    (hDsrc_all i sign j a' ha' word hw direction).2
  let out := fun i => preparedOverlayEvaluation (rootPrepare hm T')
    (rootPrepare_refines hm T') ev hPO (E_base i)
  have covers (i : ι) (z : ℂ) (time : (A_base.test i).InWindow H z.re) :
      ((A_base.test i).weaken hOv).CoverAt (out i).domain (out i).backgroundRawDomain z := by
    exact derivativeEvaluation_covers hm T' core hcut ev hspec hdom stable R O hPO
      (A_base.test i) (E_base i) z (B.coverage i z ⟨time.1, hReadyB time.2⟩)
  have transferColumn (i : ι) (u : ℝ) (col : SafeColumn (E_base i) B.threshold B.constant u) :
      SafeColumn (out i) H (max B.constant (max TB.constant TB.transitionConstant)) u := by
    have hc := TB.safe_columns i u col
    have raw (sign : Bool) (j : Fin m) (α : Space j.val)
        (word : List (ComplexDerivativeSlot (n+k))) (hw : word ∈ R.derivatives)
        (z : ℂ) (hz : z ∈ ((A_base.test i).weaken hOv).ownerRegion sign j .band)
        (time : (A_base.test i).InWindow H z.re)
        (used : ((A_base.test i).weaken hOv).MainDemandAt (R.overlay O) sign ⟨j.castSucc, α⟩ z)
        (point : ColumnPoint (A_base.test i) u sign j z) :
        logPlusNorm (((out i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
          max B.constant (max TB.constant TB.transitionConstant) *
            (((A_base.test i).geometry.determination sign j).scale j z).re := by
      unfold out
      rw [derivOutputRaw_jet_label hm T' core hcut ev hspec hdom stable hPO A_base E_base i sign _
        word z ((covers i z time).1 sign _ used)]
      exact (hc sign j α word hw z
        ⟨⟨hz, time.1, hReadyTB time.2⟩, tailDemand i used⟩ point).trans
          (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
            ((A_base.test i).geometry.scale_re_positive le_rfl (orig i sign j .band hz).1).le)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sign j α word hw z hz hu time used
      exact raw sign j α word hw z hz time used (Or.inl hu)
    · intro sign j hj α exc word hw z hzc hzd time used win
      exact raw sign j α word hw z
        (poly_entering_collar_belowSide ((A_base.test i).weaken hOv).geometry hj hzc hzd) time used
        (Or.inr ⟨hj, exc, (A_base.test i).weaken_collar_subset hOv hzc, win⟩)
    · intro sign j α l hl word hw z hz hu time used
      unfold out
      rw [derivOutputBackgroundRaw_jet_eq hm T' core hcut ev hspec hPO A_base E_base i l sign
        ⟨j.castSucc, α⟩ word z]
      exact (col.background_growth sign j α l (requestedBackgroundLabel_of_larger huse hl)
        word (hder hw) z (orig i sign j .band hz) hu ⟨time.1, hReadyB time.2⟩
        (derivativeBackground_used (T := A_base.test i) hRO (PacketTest.backgroundDemandAt_mono (orig i) used))).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _)
            ((A_base.test i).geometry.scale_re_positive le_rfl (orig i sign j .band hz).1).le)
    · intro sign j hj α l hl exc word hw z hzc hzd time used win
      unfold out
      rw [derivOutputBackgroundRaw_jet_eq hm T' core hcut ev hspec hPO A_base E_base i l sign
        ⟨j.castSucc, α⟩ word z]
      exact (col.background_entering sign j hj α l (requestedBackgroundLabel_of_larger huse hl)
        exc word (hder hw) z ((A_base.test i).weaken_collar_subset hOv hzc)
        ((A_base.test i).weaken_domain_subset hOv hzd) ⟨time.1, hReadyB time.2⟩
        (derivativeBackground_used (T := A_base.test i) hRO (PacketTest.backgroundDemandAt_mono (orig i) used)) win).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _)
            ((A_base.test i).geometry.scale_re_positive le_rfl ((A_base.test i).weaken_domain_subset hOv hzd)).le)
  let UB : UniformPacketBounds
      (A_base.weaken (PacketRequest.overlay_refines_right ((rootPrepare_refines hm T' R).trans hPO)) rfl)
      (fun i => preparedOverlayEvaluation (rootPrepare hm T') (rootPrepare_refines hm T') ev hPO
        (E_base i)) := {
      constant := max B.constant (max TB.constant TB.transitionConstant)
      constant_positive := lt_of_lt_of_le B.constant_positive (le_max_left _ _)
      threshold := H
      threshold_expressions := hH
      comparisons_diverge := by
        intro i e he
        obtain ⟨t, ht, hte⟩ := hH e he
        rw [hte]
        exact A_base.comparisons_diverge i t ht
      coverage := covers
      raw_growth := by
        intro i sign j α word hw z hz
        have time :(A_base.test i).InWindow H z.re := hz.1.2
        rw [derivOutputRaw_jet_label hm T' core hcut ev hspec hdom stable hPO A_base E_base i sign _ word
          z ((covers i z time).1 sign _ hz.2)]
        exact (TB.growth i sign j α word hw z ⟨⟨ hz.1.1, time.1, hReadyTB time.2⟩,
          tailDemand i hz.2⟩).trans
          (add_le_add
            ( mul_le_mul_of_nonneg_right ( (le_max_left _ _).trans (le_max_right _ _))
            ((A_base.test i).geometry.scale_re_positive le_rfl (orig i sign j .band hz.1.1).1).le)
            ( mul_le_mul_of_nonneg_right ( (le_max_left _ _).trans (le_max_right _ _))
            ((A_base.test i).path.enteringExceptional_nonnegative j)))
      side_growth := by
        intro i sign j α word hw z hz used
        rw [derivOutputRaw_jet_label hm T' core hcut ev hspec hdom stable hPO A_base E_base i sign _
          word z ((covers i z hz.2).1 sign _ used)]
        exact (TB.side_growth i sign j α word hw z ⟨hz.1, hz.2.1, hReadyTB hz.2.2⟩
          (derivativeTail_used hm (R := R) O (T := A_base.test i)
            (PacketTest.mainDemandAt_mono (orig i) used))).trans
            (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
              ((A_base.test i).geometry.scale_re_positive le_rfl (orig i sign j .fringe hz.1).1).le)
      background_raw_growth := by
        intro i sign j α l hl word hw z hz hr used
        rw [derivOutputBackgroundRaw_jet_eq hm T' core hcut ev hspec hPO A_base E_base i l sign
          ⟨j.castSucc, α⟩ word z]
        have hz := orig i sign j .band hz
        have hzdom : z ∈ ((A_base.test i).geometry.room sign j).domain :=
          BandRoom.belowSide_subset_domain _ hz
        refine (B.background_raw_growth i sign j α l
          (requestedBackgroundLabel_of_larger huse hl) word (hder hw) z hz
          ⟨hr.1, hReadyB hr.2⟩ (derivativeBackground_used (T := A_base.test i) hRO (PacketTest.backgroundDemandAt_mono (orig i) used))).trans
          (add_le_add ?_ ?_)
        · exact mul_le_mul_of_nonneg_right (le_max_left _ _)
            ((A_base.test i).geometry.scale_re_positive le_rfl hzdom).le
        · exact mul_le_mul_of_nonneg_right (le_max_left _ _)
            ((A_base.test i).path.enteringExceptional_nonnegative j)
      background_raw_side := by
        intro i sign j α l hl word hw z hz hr used
        rw [derivOutputBackgroundRaw_jet_eq hm T' core hcut ev hspec hPO A_base E_base i l sign
          ⟨j.castSucc, α⟩ word z]
        have hz := orig i sign j .fringe hz
        have hzdom : z ∈ ((A_base.test i).geometry.room sign j).domain :=
          BandRoom.belowSide_subset_domain _ (BandRoom.fringe_subset_belowSide _ hz)
        exact (B.background_raw_side i sign j α l
          (requestedBackgroundLabel_of_larger huse hl) word (hder hw) z hz
          ⟨hr.1, hReadyB hr.2⟩ (derivativeBackground_used (T := A_base.test i) hRO (PacketTest.backgroundDemandAt_mono (orig i) used))).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _)
            ((A_base.test i).geometry.scale_re_positive le_rfl hzdom).le)
      background_jets := by
        obtain ⟨Kb, hKb⟩ := B.background_jets
        refine ⟨Kb, fun i sign j l word hw z hz hr => ?_⟩
        rw [rooms] at hz
        rw [derivOutputBackground_jet_eq hm T' core hcut ev hspec hPO A_base E_base i sign j l word z]
        exact hKb i sign j l word (hder hw) z hz (hReadyB hr)
      safe_columns := by
        intro i a hstart hready
        obtain ⟨u, hu, D⟩ := B.safe_columns i a
          (((A_base.test i).weaken_commonStart_of_backstep hOv rfl).symm.trans_lt hstart) (fun u hu => hReadyB (hready u hu))
        exact ⟨u, hu, transferColumn i u D⟩
      transition := by
        intro t ht
        have htS : t ∈ (tailRequested (⟨0, hm⟩ : Fin m) 0 (derivativeWindow R O)).transitions := ht
        have htG : t ∈ (derivativeWindow R O).transitions := ht
        have hPT : (sourcePrefixTruncation core.tree t.sign t.band t.prefixValues t.budget).terms =
            (TB.transition t htS).truncation.terms := by
          rw [hTBtrunc t htS, htree]
        have hTP : (sourcePrefixTruncation core.tree t.sign t.band t.prefixValues t.budget).terms =
            (sourcePrefixTruncation T'.atlas.tree t.sign t.band t.prefixValues t.budget).terms := by
          rw [htree]
        refine
          { truncation := sourcePrefixTruncation core.tree t.sign t.band t.prefixValues t.budget
            truncation_terms := fun a ha => (TB.transition t htS).truncation_terms a (by
              rw [← hPT]; exact ha)
            evaluation := fun i => {
              atom_domains := ?_
              jet := fun word z => (TB.transition t htS).remainder i word z
              local_formula := ?_ }
            estimate := fun i word hw z hz => le_trans
              ((TB.transition t htS).estimate i word hw z ⟨hz.1, hz.2.1, hReadyTr hz.2.2⟩)
              (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _))
                (Real.exp_pos _).le) }
        · -- the atoms of the transition formula are defined on the output domains
          intro a ha
          have hfr := fringes i t htG
          rcases (mem_atoms_transition_iff t.sign t.band t.prefixValues _ a).mp ha with
            rfl | ⟨c, hc, rfl | rfl⟩
          · intro z hz
            show z ∈ (preparedOverlayEvaluation (rootPrepare hm T') (rootPrepare_refines hm T') ev hPO
              (E_base i)).domain t.sign _
            rw [derivOutput_domain_eq hm T' core ev hdom stable hPO A_base E_base i t.sign _]
            exact (hfr z ⟨hz.1, hz.2.1, hReadyF hz.2.2⟩).1
          · intro z hz
            exact hz.1.1
          · intro z hz
            have hc' : c ∈ (sourcePrefixTruncation T'.atlas.tree t.sign t.band t.prefixValues
                t.budget).terms := by
              rw [← hTP]
              exact Finset.mem_toList.mp hc
            show z ∈ (preparedOverlayEvaluation (rootPrepare hm T') (rootPrepare_refines hm T') ev hPO
              (E_base i)).domain t.sign _
            rw [derivOutput_domain_eq hm T' core ev hdom stable hPO A_base E_base i t.sign _]
            exact (hfr z ⟨hz.1, hz.2.1, hReadyF hz.2.2⟩).2 c hc'
        · -- the local formula: the tail's local representatives at the point
          intro z hz
          have hfr := fringes i t htG
          obtain ⟨Wt, p, ch, ρ, hWt, hxWt, hWtp, hptag, hWtc, hWtρ, hρtag, hrem⟩ :=
            (TB.transition t htS).local_remainder i z ⟨hz.1, hz.2.1, hReadyTr hz.2.2⟩
          let Pf : ComplexSpace (n + k) → ℂ := fun y =>
            (T'.atlas.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).value p y
          let Rf : ComplexSpace (n + k) → ℂ := fun y => (C.logarithm t.sign t.band t.band).value ρ y
          let Cf : ℝ → ComplexSpace (n + k) → ℂ := fun c y =>
            if h : c ∈ (TB.transition t htS).truncation.terms then
              (T'.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues c)).value (ch ⟨c, h⟩) y
            else 0
          have hzE : z ∈ ((A_base.test i).geometry.room t.sign t.band).domain :=
            (A_base.test i).weaken_domain_subset hOv hz.1.1
          -- the output domain of the parent and of every retained child contains the point
          have hparent : z ∈
              (preparedOverlayEvaluation (rootPrepare hm T') (rootPrepare_refines hm T') ev hPO
                (E_base i)).domain t.sign ⟨t.band.castSucc, t.prefixValues⟩ := by
            rw [derivOutput_domain_eq hm T' core ev hdom stable hPO A_base E_base i t.sign _]
            exact (hfr z ⟨hz.1, hz.2.1, hReadyF hz.2.2⟩).1
          have hchild : ∀ c ∈ (sourcePrefixTruncation core.tree t.sign t.band t.prefixValues
              t.budget).terms, z ∈
              (preparedOverlayEvaluation (rootPrepare hm T') (rootPrepare_refines hm T') ev hPO
                (E_base i)).domain t.sign (PacketLabel.child t.band t.prefixValues c) := by
            intro c hc
            have hc' : c ∈ (sourcePrefixTruncation T'.atlas.tree t.sign t.band t.prefixValues
                t.budget).terms := by
              rw [← hTP]
              exact hc
            rw [derivOutput_domain_eq hm T' core ev hdom stable hPO A_base E_base i t.sign _]
            exact (hfr z ⟨hz.1, hz.2.1, hReadyF hz.2.2⟩).2 c hc'
          obtain ⟨W, v, hW, hxW, hat, hreg, hcomp⟩ := transition_local_of_jets
            (preparedOverlayEvaluation (rootPrepare hm T') (rootPrepare_refines hm T') ev hPO
              (E_base i)) t.sign t.band t.prefixValues _ hparent hchild hz.1 Pf Rf Cf Wt hWt hxWt
            (((T'.atlas.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).smooth p).mono hWtp)
            (((C.logarithm t.sign t.band t.band).smooth ρ).mono hWtρ)
            (fun c hc => by
              have hcT : c ∈ (TB.transition t htS).truncation.terms := by
                rw [← hPT]
                exact hc
              have hfun : Cf c = fun y => (T'.atlas.raw t.sign
                  (PacketLabel.child t.band t.prefixValues c)).value (ch ⟨c, hcT⟩) y :=
                funext fun y => dif_pos hcT
              rw [hfun]
              exact (((T'.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues c)).smooth
                (ch ⟨c, hcT⟩)).mono (hWtc ⟨c, hcT⟩).1))
            (fun w => by
              have hzE := hparent
              have hzL : z ∈ ((T'.evaluate (derivativeWindow R O) (rootTailRequest hm (derivativeWindow R O)) O
                  hW₀ (A_base.test i) (E_base i)).domain t.sign ⟨t.band.castSucc, t.prefixValues⟩) := by
                rw [← derivOutput_domain_eq hm T' core ev hdom stable hPO A_base E_base i t.sign _]
                exact hzE
              rw [derivOutputRaw_jet_label hm T' core hcut ev hspec hdom stable hPO A_base E_base i t.sign _
                w z hzE]
              obtain ⟨r2, hx2, htag2, hjet2⟩ := liftedEvaluation_rep_at
                ((T'.evaluate (derivativeWindow R O) (rootTailRequest hm (derivativeWindow R O)) O hW₀
                  (A_base.test i) (E_base i)).raw t.sign ⟨t.band.castSucc, t.prefixValues⟩) hzL
              rw [hjet2 w]
              exact rep_jet_eq (htag2.trans (((T'.evaluate (derivativeWindow R O)
                (rootTailRequest hm (derivativeWindow R O)) O hW₀ (A_base.test i) (E_base i)).lift
                t.sign t.band t.prefixValues).trans hptag.symm)) hx2 (hWtp hxWt) w)
            (fun w => by
              rw [derivOutputLogarithm_jet_eq hm T' core hcut ev hspec hPO A_base E_base i t.sign
                t.band t.band w z]
              obtain ⟨r3, hx3, htag3, hjet3⟩ := liftedEvaluation_rep_at
                ((E_base i).logarithm t.sign t.band t.band) hzE
              rw [hjet3 w]
              exact rep_jet_eq (htag3.trans (((E_base i).logarithm_lift t.sign t.band t.band).trans
                hρtag.symm)) hx3 (hWtρ hxWt) w)
            (fun c hc w => by
              have hcT : c ∈ (TB.transition t htS).truncation.terms := by
                rw [← hPT]
                exact hc
              have hzE := hchild c hc
              have hzL : z ∈ ((T'.evaluate (derivativeWindow R O) (rootTailRequest hm (derivativeWindow R O)) O
                  hW₀ (A_base.test i) (E_base i)).domain t.sign
                  (PacketLabel.child t.band t.prefixValues c)) := by
                rw [← derivOutput_domain_eq hm T' core ev hdom stable hPO A_base E_base i t.sign _]
                exact hzE
              rw [derivOutputRaw_jet_label hm T' core hcut ev hspec hdom stable hPO A_base E_base i t.sign _
                w z hzE]
              obtain ⟨r2, hx2, htag2, hjet2⟩ := liftedEvaluation_rep_at
                ((T'.evaluate (derivativeWindow R O) (rootTailRequest hm (derivativeWindow R O)) O hW₀
                  (A_base.test i) (E_base i)).raw t.sign
                  (PacketLabel.child t.band t.prefixValues c)) hzL
              rw [hjet2 w]
              have hfun : Cf c = fun y => (T'.atlas.raw t.sign
                  (PacketLabel.child t.band t.prefixValues c)).value (ch ⟨c, hcT⟩) y :=
                funext fun y => dif_pos hcT
              rw [hfun]
              exact rep_jet_eq (htag2.trans (hWtc ⟨c, hcT⟩).2.symm) hx2 ((hWtc ⟨c, hcT⟩).1 hxWt) w)
          refine ⟨W, v, hW, hxW, hat, hreg, fun word => ?_⟩
          have hF : (fun y => (T'.atlas.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).value p y -
              ∑ a : (TB.transition t htS).truncation.terms,
                Complex.exp (-(a.val : ℂ) * Complex.exp ((C.logarithm t.sign t.band t.band).value ρ y)) *
                  (T'.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).value (ch a) y) =
              transitionComposite Pf Cf Rf (sourcePrefixTruncation core.tree t.sign t.band
                t.prefixValues t.budget).terms := by
            funext y
            simp only [transitionComposite]
            rw [hPT]
            congr 1
            apply sum_subtype_eq_finset
            intro a
            simp only [Cf, dif_pos a.2, Pf, Rf]
          show (TB.transition t htS).remainder i word z = _
          rw [hrem word]
          exact (congrArg (fun F => complexIndependentJet word F ((A_base.test i).input z)) hF).trans
            (hcomp word).symm
      joinPrecision := B.joinPrecision
      joinPrecision_positive := B.joinPrecision_positive
      fringePrecision := B.fringePrecision
      fringePrecision_positive := B.fringePrecision_positive
      background_join := by
        intro i sign j hj l z hz hr
        rw [rooms] at hz
        rw [derivOutputBackground_jet_eq hm T' core hcut ev hspec hPO A_base E_base i sign j l [] z,
          derivOutputBackground_jet_eq hm T' core hcut ev hspec hPO A_base E_base i sign
            ⟨j.val + 1, hj⟩ l [] z]
        exact (B.background_join i sign j hj l z hz (hReadyB hr)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      background_fringe := by
        intro i sign j hj l z hz hr
        rw [rooms] at hz
        rw [derivOutputBackground_jet_eq hm T' core hcut ev hspec hPO A_base E_base i sign j l [] z,
          derivOutputBackground_jet_eq hm T' core hcut ev hspec hPO A_base E_base i sign
            ⟨j.val + 1, hj⟩ l [] z]
        exact (B.background_fringe i sign j hj l z hz (hReadyB hr)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      sourceCount := max B.sourceCount TB.sourceCount
      sourcePrecision := min B.sourcePrecision TB.sourcePrecision
      sourcePrecision_positive := lt_min B.sourcePrecision_positive TB.sourcePrecision_positive
      sources := fun i sign j a' ha' word hw direction =>
        Dsrc i sign j a' ha' word hw direction
      source_count := fun i sign j a' ha' word hw direction =>
        (hDsrc i sign j a' ha' word hw direction).1
      source_precision := fun i sign j a' ha' word hw direction q =>
        (hDsrc i sign j a' ha' word hw direction).2.1 q
      source_prefactor := fun i sign j a' ha' word hw direction q =>
        (hDsrc i sign j a' ha' word hw direction).2.2.1 q
      source_cost_lower := fun i sign j a' ha' word hw direction q =>
        (hDsrc i sign j a' ha' word hw direction).2.2.2.1 q
    }
  let FD : FixedSourceLossData
      (A_base.weaken (PacketRequest.overlay_refines_right
        ((rootPrepare_refines hm T' R).trans hPO)) rfl)
      (fun i => preparedOverlayEvaluation (rootPrepare hm T')
        (rootPrepare_refines hm T') ev hPO (E_base i)) UB := {
    normalization := by
      intro i sign r hr
      have FE := B.normalization i sign r hr
      refine { atom_domains := ?_, jet := FE.jet, local_formula := ?_ }
      · intro a ha
        obtain ⟨l, rfl⟩ := List.mem_ofFn.mp (normalization_atom_mem sign r.band r.exponent a ha)
        exact fun z hz => hz
      · intro z hz
        have hzOut := hz
        rw [rooms] at hz
        obtain ⟨W, vC, hW, hxW, hat, -, hjet⟩ := FE.local_formula z hz
        -- the base evaluation's logarithm representatives at the point
        have hρ : ∀ l : Fin m, ∃ ρ : (C.logarithm sign r.band l).Representative,
            (A_base.test i).input z ∈ (C.logarithm sign r.band l).domain ρ ∧
            (C.logarithm sign r.band l).tag ρ = ((E_base i).logarithm sign r.band l).lift ∧
            ∀ w, ((E_base i).logarithm sign r.band l).jet w z =
              complexIndependentJet w ((C.logarithm sign r.band l).value ρ)
                ((A_base.test i).input z) :=
          fun l => liftedEvaluation_rep_at ((E_base i).logarithm sign r.band l) hz
        choose ρ hρx hρt hρj using hρ
        -- the formula's own representatives of those logarithms, matched by tag
        have hC : ∀ l : Fin m, ∃ rC : (C.logarithm sign r.band l).Representative,
            (C.logarithm sign r.band l).tag rC = ((E_base i).logarithm sign r.band l).lift ∧
            W ⊆ (C.logarithm sign r.band l).domain rC ∧
            Set.EqOn (vC (PacketAtom.logarithm sign r.band l))
              ((C.logarithm sign r.band l).value rC) W := by
          intro l
          obtain ⟨rC, h1, h2, h3⟩ := hat _ (logarithm_mem_normalization (C0 := C) sign r.band
            r.exponent l)
          exact ⟨rC, h1, h2, h3⟩
        choose rC hrCt hrCs hrCe using hC
        let U : Set (ComplexSpace (n + k)) :=
          W ∩ ⋂ l : Fin m, (C.logarithm sign r.band l).domain (ρ l)
        have hU : IsOpen U := hW.inter (isOpen_iInter_of_finite fun l =>
          (C.logarithm sign r.band l).domain_open (ρ l))
        have hxU : (A_base.test i).input z ∈ U := ⟨hxW, Set.mem_iInter.mpr fun l => hρx l⟩
        have hRc : ∀ l, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (C.logarithm sign r.band l).value (ρ l) y) U :=
          fun l => ((C.logarithm sign r.band l).smooth (ρ l)).mono
            (fun y hy => Set.mem_iInter.mp hy.2 l)
        obtain ⟨W', v', hW', hxW', hat', hreg', hjet'⟩ := normalization_local_of_jets
          (preparedOverlayEvaluation (rootPrepare hm T') (rootPrepare_refines hm T') ev hPO
            (E_base i)) sign r.band r.exponent hzOut
          (fun l => (C.logarithm sign r.band l).value (ρ l)) U hU hxU hRc
          (fun l w => (derivOutputLogarithm_jet_eq hm T' core hcut ev hspec hPO A_base E_base i
            sign r.band l w z).trans (hρj l w))
        refine ⟨W', v', hW', hxW', hat', hreg', fun word => ?_⟩
        have hfunC : (PacketFormula.normalization sign r.band r.exponent :
            PacketFormula C).eval vC = fun y => Complex.exp (∑ l : Fin m,
              (r.exponent l : ℂ) * Complex.exp (vC (PacketAtom.logarithm sign r.band l) y)) :=
          funext fun y => normalization_eval_eq vC sign r.band r.exponent y
        have hJC : ∀ l : Fin m, JetEqAt (fun y => vC (PacketAtom.logarithm sign r.band l) y)
            (fun y => (C.logarithm sign r.band l).value (ρ l) y) ((A_base.test i).input z) :=
          fun l w => (cIJ_congr_on_open hW (hrCe l) w hxW).trans
            (rep_jet_eq ((hrCt l).trans (hρt l).symm) (hrCs l hxW) (hρx l) w)
        have hsmooth : ∀ l : Fin m, ContDiffOn ℝ (⊤ : ℕ∞)
            (fun y => vC (PacketAtom.logarithm sign r.band l) y) U := fun l =>
          (((C.logarithm sign r.band l).smooth (rC l)).mono (fun y hy => hrCs l hy.1)).congr
            (fun y hy => hrCe l hy.1)
        have hJ2 := normalization_jetEqAt (L := fun l y => vC (PacketAtom.logarithm sign r.band l) y)
          (L' := fun l y => (C.logarithm sign r.band l).value (ρ l) y) hU r.exponent hxU hsmooth
          hRc hJC
        exact (hjet word).trans ((congrArg (fun F => complexIndependentJet word F
          ((A_base.test i).input z)) hfunC).trans ((hJ2 word).trans (hjet' word).symm))
    joinWeight := B.joinWeight
    joinWeight_nonnegative := B.joinWeight_nonnegative
    joinReserve := reserve
    joinReserve_positive := B.joinReserve_positive.trans_le hreserve
    joinReserve_lt_one := hres1
    join_precision_room := by
      intro s j hj
      obtain ⟨-, -, -, -, -, -, hc7⟩ := hDsrc s.member s.sign s.band s.atom s.requested s.word s.word_requested s.direction
      obtain ⟨sB, hsB, hmem, -, -, -, hres⟩ := hc7 s.index j hj
      have hP := B.join_precision_room sB j hsB
      generalize hX : sB.term.precision * sB.term.costLower = X at hP hres
      rw [hmem] at hP
      exact hP.trans hres
  }
  refine ⟨{
    uniform := UB
    fixed := FD
    constant_ge := le_max_left _ _
    threshold_mem := fun e he => List.mem_append_left _ (List.mem_append_right _ he)
    joinWeight_eq := rfl
    normalization_jet := fun _ _ _ _ _ _ => rfl
    transition_truncation := fun _ _ => rfl
    safe_columns := transferColumn
    sources := by
      intro s' hs'
      obtain ⟨-, -, -, -, hc5, -, -⟩ := hDsrc s'.member s'.sign s'.band s'.atom s'.requested s'.word s'.word_requested s'.direction
      obtain ⟨sB, hsB, hmem, hsg, hbd, hcorr⟩ := hc5 s'.index hs'
      exact ⟨sB, hsB, hmem, hsg, hbd, fun z hz => (hcorr z ((A_base.test s'.member).weaken_domain_subset hOv hz.1.1.1.1) hz.1.1.2.2 hz.2).1,
        fun z hz => (hcorr z ((A_base.test s'.member).weaken_domain_subset hOv hz.1.1.1.1) hz.1.1.2.2 hz.2).2⟩
    source_rules := by
      intro s' c hc
      obtain ⟨-, -, -, -, -, hc6, -⟩ := hDsrc s'.member s'.sign s'.band s'.atom
        s'.requested s'.word s'.word_requested s'.direction
      obtain ⟨sB, hsB, hmem, hsg, hbd, hcorr⟩ := hc6 s'.index c hc
      exact ⟨sB, hsB, hmem, hsg, hbd, fun z hz => (hcorr z ((A_base.test s'.member).weaken_domain_subset hOv hz.1.1.1.1) hz.1.1.2.2 hz.2).1,
        fun z hz => (hcorr z ((A_base.test s'.member).weaken_domain_subset hOv hz.1.1.1.1) hz.1.1.2.2 hz.2).2⟩
    joins := by
      intro s' j hs'
      obtain ⟨-, -, -, -, -, -, hc7⟩ := hDsrc s'.member s'.sign s'.band s'.atom s'.requested s'.word s'.word_requested s'.direction
      obtain ⟨sB, hsB, hmem, hsg, hbd, hact, hres⟩ := hc7 s'.index j hs'
      exact ⟨sB, hsB, hmem, hsg, hbd, fun z hz => hact z ((A_base.test s'.member).weaken_domain_subset hOv hz.1.1.1.1) hz.1.1.2.2 hz.2, hres⟩
  }, rfl, rfl, hreserve, ?_⟩
  intro theta hfactor
  refine ⟨le_min zero_le_one hfactor.factor_nonnegative, ?_, ?_⟩
  · apply le_min
    · exact (mul_le_mul_of_nonneg_right (min_le_left 1 theta)
        B.sourcePrecision_positive.le).trans_eq (one_mul _)
    · exact (mul_le_mul_of_nonneg_right (min_le_right 1 theta)
        B.sourcePrecision_positive.le).trans hfactor.common_precision
  · intro s'
    obtain ⟨s, hmem, hsign, hband, hmechanism, hcost, hprecision, hlower, hactive⟩ :=
      hOrigins s'.member s'.sign s'.band s'.atom s'.requested s'.word
        s'.word_requested s'.direction theta hfactor s'.index
    exact ⟨s, hmem, hsign, hband, hmechanism, hcost, hprecision, hlower,
      fun z hz => hactive z ((A_base.test s'.member).weaken_domain_subset hOv hz.1.1.1.1) hz.1.1.2.2 hz.2⟩

/-- Select full tail bounds with their source factors and canonical
truncations, then build the fixed derivative output from that same witness.
Source: 03-separation.tex:174–204; 04-calculus.tex:356–402,407–489. -/
theorem derivFixedSourceData_with_source_controls {C : PacketCore Tag F n b} {D : PacketData C} (hm : 0 < m)
    {g : Bool → LiftedFunction Tag (n + k)} (T' : PacketTailCore C D ⟨0, hm⟩ 0 g)
    (theta : PacketRequest m n k b → ℝ)
    (hcontrols : SourceTruncatedTailFactorTransport T' theta) (stable : TailBackstepStable T') (core : PacketCore Tag F n b) (htree : core.tree = T'.atlas.tree)
    (hcut : core.Cutoff = C.Cutoff)
    (hbatlas : core.backgroundAtlas = C.backgroundAtlas) (hbackground : core.background = C.background)
    (hlog : core.logarithm = C.logarithm) (hcutoff : ∀ c, core.cutoff c = C.cutoff (cast hcut c))
    (ev : PreparedOverlayEvaluate C core (rootPrepare hm T') (rootPrepare_refines hm T'))
    (hspec : DerivEvaluateSpec hm T' core hcut ev) (hdom : DerivEvaluateDomains hm T' core ev)
    (hfringe : FringeCovered hm T')
    {R O : PacketRequest m n k b} (hPO : (rootPrepare hm T' R).Refines O)
    (ι : Type) (A_base : ControlledPacketTests F b O ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i)) (K : ℝ)
    (B : DifferentiatedPacketBounds A_base E_base)
    (hK : PacketLabelGrowth A_base E_base (rootPrepare hm T' R) K)
    (hS : derivSideNeed hm T' R K ≤ R.minimumSideWeight) :
    ∃ TB : Hilbert16.OwningSymbols.TailBoundsOn
      (tailRequested (⟨0, hm⟩ : Fin m) 0 (derivativeWindow R O)) T'.atlas A_base E_base B
      (fun i => T'.evaluate (derivativeWindow R O) (rootTailRequest hm (derivativeWindow R O)) O
        (derivativeWindow_demand hm T' stable hPO) (A_base.test i) (E_base i)),
    ∃ W : DerivFixedSourceOutput ((rootPrepare_refines hm T' R).trans hPO)
      A_base E_base B core hcut
      (fun i => preparedOverlayEvaluation (rootPrepare hm T')
        (rootPrepare_refines hm T') ev hPO (E_base i)),
      TailSourceFactorOutput B TB.toTailLabelBoundsOn (theta (derivativeWindow R O)) ∧
        (∀ t ht, (TB.transition t ht).truncation =
          sourcePrefixTruncation T'.atlas.tree t.sign t.band t.prefixValues t.budget) ∧
        W.uniform.joinPrecision = B.joinPrecision ∧
        W.uniform.sourcePrecision = min B.sourcePrecision TB.sourcePrecision ∧
        B.joinReserve ≤ W.fixed.joinReserve ∧
        DerivativeUniformSourceFactors B core hcut W.uniform (min 1 (theta (derivativeWindow R O))) := by
  classical
  have hW₀ := derivativeWindow_demand hm T' stable hPO
  have back : R.backstep ≤ O.backstep :=
    ((rootPrepare_refines hm T' R).trans hPO).2.2.2.2.2.2.2.2.2.2.1
  have shape : (derivativeWindow R O).SameGrowthShape (guardedPart R) := ⟨rfl,rfl,rfl,rfl⟩
  have hdemand := T'.demand_sameShape _ _ (rootTailRequest hm _) (rootTailRequest hm _) shape
  have hgrowth := PacketLabelGrowth.of_sameShape hdemand
    (PacketLabelGrowth.of_refines (rootPrepare_demand hm T' R) hK)
  have hside : T'.sideNeed (derivativeWindow R O) K ≤ R.minimumSideWeight :=
    (stable.side (guardedPart R) O.backstep back K).trans_le hS
  obtain ⟨TB, hfactor, hTBtrunc⟩ := hcontrols (derivativeWindow R O) (rootTailRequest hm _)
    (guardedPart_guarded (R.withBackstep O.backstep back)) O hW₀ ι A_base E_base B K hgrowth hside
  obtain ⟨W, hjoin, hprecision, hreserve, horigins⟩ :=
    derivFixedSourceData_of_tailBounds hm T' core htree hcut hbatlas hbackground hlog hcutoff
      ev hspec hdom hfringe stable hPO ι A_base E_base B K hgrowth hside TB hfactor hTBtrunc
  exact ⟨TB, W, hfactor, hTBtrunc, hjoin, hprecision, hreserve, horigins _ hfactor⟩

/-- Fix the derivative output's source decompositions, costs, precisions,
normalizations and reserved join room before any numerical loss event.
Source: 03-separation.tex:174–204; 04-calculus.tex:356–402,407–489. -/
theorem derivFixedSourceData_with_joinPrecision {C : PacketCore Tag F n b} {D : PacketData C} (hm : 0 < m)
    {g : Bool → LiftedFunction Tag (n + k)} (T' : PacketTailCore C D ⟨0, hm⟩ 0 g)
    (theta : PacketRequest m n k b → ℝ)
    (hcontrols : SourceTruncatedTailFactorTransport T' theta) (stable : TailBackstepStable T') (core : PacketCore Tag F n b) (htree : core.tree = T'.atlas.tree)
    (hcut : core.Cutoff = C.Cutoff)
    (hbatlas : core.backgroundAtlas = C.backgroundAtlas) (hbackground : core.background = C.background)
    (hlog : core.logarithm = C.logarithm) (hcutoff : ∀ c, core.cutoff c = C.cutoff (cast hcut c))
    (ev : PreparedOverlayEvaluate C core (rootPrepare hm T') (rootPrepare_refines hm T'))
    (hspec : DerivEvaluateSpec hm T' core hcut ev) (hdom : DerivEvaluateDomains hm T' core ev)
    (hfringe : FringeCovered hm T')
    {R O : PacketRequest m n k b} (hPO : (rootPrepare hm T' R).Refines O)
    (ι : Type) (A_base : ControlledPacketTests F b O ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i)) (K : ℝ)
    (B : DifferentiatedPacketBounds A_base E_base)
    (hK : PacketLabelGrowth A_base E_base (rootPrepare hm T' R) K)
    (hS : derivSideNeed hm T' R K ≤ R.minimumSideWeight) :
    ∃ W : DerivFixedSourceOutput ((rootPrepare_refines hm T' R).trans hPO)
      A_base E_base B core hcut
      (fun i => preparedOverlayEvaluation (rootPrepare hm T')
        (rootPrepare_refines hm T') ev hPO (E_base i)),
      W.uniform.joinPrecision = B.joinPrecision := by
  obtain ⟨_, W, _, _, hjoin, _⟩ := derivFixedSourceData_with_source_controls hm T' theta
    hcontrols stable core htree hcut hbatlas hbackground hlog hcutoff ev hspec hdom hfringe
    hPO ι A_base E_base K B hK hS
  exact ⟨W, hjoin⟩

/-- Fix the derivative source data and normalization witnesses before a numerical loss level.
Source: 03-separation.tex:174–204; 04-calculus.tex:356–402,407–489. -/
theorem derivFixedSourceData_exists {C : PacketCore Tag F n b} {D : PacketData C} (hm : 0 < m)
    {g : Bool → LiftedFunction Tag (n + k)} (T' : PacketTailCore C D ⟨0, hm⟩ 0 g)
    (theta : PacketRequest m n k b → ℝ)
    (hcontrols : SourceTruncatedTailFactorTransport T' theta) (stable : TailBackstepStable T') (core : PacketCore Tag F n b) (htree : core.tree = T'.atlas.tree)
    (hcut : core.Cutoff = C.Cutoff)
    (hbatlas : core.backgroundAtlas = C.backgroundAtlas) (hbackground : core.background = C.background)
    (hlog : core.logarithm = C.logarithm) (hcutoff : ∀ c, core.cutoff c = C.cutoff (cast hcut c))
    (ev : PreparedOverlayEvaluate C core (rootPrepare hm T') (rootPrepare_refines hm T'))
    (hspec : DerivEvaluateSpec hm T' core hcut ev) (hdom : DerivEvaluateDomains hm T' core ev)
    (hfringe : FringeCovered hm T')
    {R O : PacketRequest m n k b} (hPO : (rootPrepare hm T' R).Refines O)
    (ι : Type) (A_base : ControlledPacketTests F b O ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i)) (K : ℝ)
    (B : DifferentiatedPacketBounds A_base E_base)
    (hK : PacketLabelGrowth A_base E_base (rootPrepare hm T' R) K)
    (hS : derivSideNeed hm T' R K ≤ R.minimumSideWeight) :
    Nonempty (DerivFixedSourceOutput ((rootPrepare_refines hm T' R).trans hPO)
      A_base E_base B core hcut
      (fun i => preparedOverlayEvaluation (rootPrepare hm T')
        (rootPrepare_refines hm T') ev hPO (E_base i))) := by
  obtain ⟨W, -⟩ := derivFixedSourceData_with_joinPrecision hm T' theta hcontrols stable core htree hcut hbatlas
    hbackground hlog hcutoff ev hspec hdom hfringe hPO ι A_base E_base K B hK hS
  exact ⟨W⟩

/-- The fixed tail's numerical raw losses transfer to the derivative evaluation.
Both the base factors and its full current-scale bounds are passed to the tail.
Source: 04-calculus.tex:280–313,407–415,455–489. -/
theorem derivRawLossTransport {C : PacketCore Tag F n b} {D : PacketData C} (hm : 0 < m)
    {g : Bool → LiftedFunction Tag (n + k)} (T' : PacketTailCore C D ⟨0, hm⟩ 0 g)
    (core : PacketCore Tag F n b) (hcut : core.Cutoff = C.Cutoff)
    (ev : PreparedOverlayEvaluate C core (rootPrepare hm T') (rootPrepare_refines hm T'))
    (hspec : DerivEvaluateSpec hm T' core hcut ev) (hdom : DerivEvaluateDomains hm T' core ev) (stable : TailBackstepStable T')
    {R O : PacketRequest m n k b} (hPO : (rootPrepare hm T' R).Refines O)
    {ι : Type} (A_base : ControlledPacketTests F b O ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i)) (B : DifferentiatedPacketBounds A_base E_base)
    (TB : TailLabelBoundsOn (tailRequested (⟨0, hm⟩ : Fin m) 0 (derivativeWindow R O)) T'.atlas
      A_base E_base B (fun i => T'.evaluate (derivativeWindow R O) (rootTailRequest hm (derivativeWindow R O)) O
        (derivativeWindow_demand hm T' stable hPO) (A_base.test i) (E_base i))) :
    ∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c → ∀ i sign (j : Fin m) z cost,
      z ∈ ((A_base.test i).geometry.room sign j).domain →
      B.LossControlledAt eta c i sign j z cost →
      ∀ sign' α, (A_base.test i).MainLossDemandAt R sign' α z →
      ∀ word ∈ (R.overlay O).derivatives,
      z ∈ (preparedOverlayEvaluation (rootPrepare hm T') (rootPrepare_refines hm T') ev hPO
        (E_base i)).lossDomain sign' α →
      logPlusNorm (((preparedOverlayEvaluation (rootPrepare hm T') (rootPrepare_refines hm T')
        ev hPO (E_base i)).raw sign' α).jet word z) ≤
        max TB.lossFactor 1 * (eta * cost + c) + TB.lossOffset := by
  intro eta c heta hc i sign j z cost hz hLC sign' α hα word hw hdl
  have hM1 : (1 : ℝ) ≤ max TB.lossFactor 1 := le_max_right _ _
  have hMlf : TB.lossFactor ≤ max TB.lossFactor 1 := le_max_left _ _
  have hlo : 0 ≤ TB.lossOffset := TB.lossOffset_nonnegative
  have hX : 0 ≤ eta * cost + c :=
    (abs_add_logPlusNorm_nonneg _ _).trans (hLC.2 sign j j le_rfl hz)
  have hd : z ∈ (preparedOverlayEvaluation (rootPrepare hm T') (rootPrepare_refines hm T')
        ev hPO (E_base i)).domain sign' α := by
    unfold PacketEvaluation.lossDomain at hdl
    split_ifs at hdl
    · exact hdl.2
    · exact hdl
  have hdL : z ∈ (T'.evaluate (derivativeWindow R O) (rootTailRequest hm (derivativeWindow R O)) O
      (derivativeWindow_demand hm T' stable hPO) (A_base.test i) (E_base i)).domain
      sign' α := by
    rw [← derivOutput_domain_eq hm T' core ev hdom stable hPO A_base E_base i sign' α]
    exact hd
  rw [derivOutputRaw_jet_label hm T' core hcut ev hspec hdom stable hPO A_base E_base i sign' α word z hd]
  exact (TB.losses eta c heta hc i sign j z cost hz hLC.1 hLC.2 sign' α
    (derivativeTail_loss hm O hα) word hw
    (TailEvalOn.mem_lossDomain (fun h => by
      unfold PacketEvaluation.lossDomain at hdl
      rw [dite_eq_left h] at hdl
      exact (A_base.test i).ownerRegion_weaken_subset
        (PacketRequest.overlay_refines_right ((rootPrepare_refines hm T' R).trans hPO)) _ _ .band hdl.1) hdL)).trans
    ((loss_tail_le hX hlo hMlf hM1).trans (le_of_eq (by ring)))

/-- The fixed tail's later-band numerical factors transfer to the derivative
with the same coefficient pair as the raw losses.
Source: 03-separation.tex:197–202; 04-calculus.tex:425–429. -/
theorem derivJoinLossTransport {C : PacketCore Tag F n b} {D : PacketData C} (hm : 0 < m)
    {g : Bool → LiftedFunction Tag (n + k)} (T' : PacketTailCore C D ⟨0, hm⟩ 0 g)
    (core : PacketCore Tag F n b) (hcut : core.Cutoff = C.Cutoff)
    (ev : PreparedOverlayEvaluate C core (rootPrepare hm T') (rootPrepare_refines hm T'))
    (hspec : DerivEvaluateSpec hm T' core hcut ev) (hdom : DerivEvaluateDomains hm T' core ev) (stable : TailBackstepStable T')
    {R O : PacketRequest m n k b} (hPO : (rootPrepare hm T' R).Refines O)
    {ι : Type} (A_base : ControlledPacketTests F b O ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i)) (B : DifferentiatedPacketBounds A_base E_base)
    (TB : TailLabelBoundsOn (tailRequested (⟨0, hm⟩ : Fin m) 0 (derivativeWindow R O)) T'.atlas
      A_base E_base B (fun i => T'.evaluate (derivativeWindow R O) (rootTailRequest hm (derivativeWindow R O)) O
        (derivativeWindow_demand hm T' stable hPO) (A_base.test i) (E_base i))) :
    ∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c → ∀ i (j : Fin m) z,
      JoinFactorsBoundedAt A_base E_base i j z
        (eta * (A_base.test i).path.joinCost j z.re + c) →
      JoinFactorsBoundedAt (A_base.weaken (PacketRequest.overlay_refines_right
          ((rootPrepare_refines hm T' R).trans hPO)) rfl)
        (fun i => preparedOverlayEvaluation (rootPrepare hm T') (rootPrepare_refines hm T') ev hPO
          (E_base i)) i j z
        ((max TB.lossFactor 1 * eta) * (A_base.test i).path.joinCost j z.re +
          (max TB.lossFactor 1 * c + TB.lossOffset)) := by
  have hRO : R.Refines O := (rootPrepare_refines hm T' R).trans hPO
  have huse : ∀ u ∈ R.domainUses, u ∈ O.domainUses := hRO.2.2.2.1
  have hder : R.derivatives ⊆ O.derivatives := hRO.2.2.1
  have hM1 : (1 : ℝ) ≤ max TB.lossFactor 1 := le_max_right _ _
  have hMlf : TB.lossFactor ≤ max TB.lossFactor 1 := le_max_left _ _
  have hlo : 0 ≤ TB.lossOffset := TB.lossOffset_nonnegative
  intro eta c heta hc i j z hJ
  have hJB := hJ
  unfold JoinFactorsBoundedAt at hJB
  obtain ⟨hJ1, hJ2, hJ3, hJ4⟩ := hJB
  unfold JoinFactorsBoundedAt
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro sign l α hjl hα word hw hzl hdz
    have hzl := (A_base.test i).weaken_domain_subset (PacketRequest.overlay_refines_right hRO) hzl
    try dsimp only at hdz ⊢
    have hJnn : 0 ≤ (A_base.test i).path.joinCost j z.re :=
      joinCost_nonneg_on_room (A_base.test i) sign l j hzl
    have hX : 0 ≤ eta * (A_base.test i).path.joinCost j z.re + c :=
      add_nonneg (mul_nonneg heta hJnn) hc
    have hdL : z ∈ (T'.evaluate (derivativeWindow R O) (rootTailRequest hm (derivativeWindow R O)) O
        (derivativeWindow_demand hm T' stable hPO) (A_base.test i) (E_base i)).domain
        sign ⟨l.castSucc, α⟩ := by
      rw [← derivOutput_domain_eq hm T' core ev hdom stable hPO A_base E_base i sign ⟨l.castSucc, α⟩]
      exact hdz
    have hTBl := TB.join_losses eta c heta hc i j z hJ sign l α hjl
      (derivativeTail_used hm (R := R) O (T := A_base.test i)
        (PacketTest.mainDemandAt_mono ((A_base.test i).ownerRegion_weaken_subset
          (PacketRequest.overlay_refines_right hRO)) hα)) word hw hzl hdL
    rw [derivOutputRaw_jet_label hm T' core hcut ev hspec hdom stable hPO A_base E_base i sign
      ⟨l.castSucc, α⟩ word z hdz]
    exact hTBl.trans ((loss_tail_le hX hlo hMlf hM1).trans (le_of_eq (by ring)))
  · intro sign l α l' hjl hl word hw hzl used hdz
    have hzl := (A_base.test i).weaken_domain_subset (PacketRequest.overlay_refines_right hRO) hzl
    try dsimp only at hdz ⊢
    have hJnn : 0 ≤ (A_base.test i).path.joinCost j z.re :=
      joinCost_nonneg_on_room (A_base.test i) sign l j hzl
    have hX : 0 ≤ eta * (A_base.test i).path.joinCost j z.re + c :=
      add_nonneg (mul_nonneg heta hJnn) hc
    have hdB : z ∈ (E_base i).backgroundRawDomain l' sign ⟨l.castSucc, α⟩ := by
      rw [← derivOutputBackgroundRawDomain_eq hm T' core hcut ev hspec hPO A_base E_base i l' sign
        ⟨l.castSucc, α⟩]
      exact hdz
    have hB := hJ2 sign l α l' hjl (requestedBackgroundLabel_of_larger huse hl) word (hder hw) hzl
      (derivativeBackground_used (T := A_base.test i) hRO (PacketTest.backgroundDemandAt_mono
        ((A_base.test i).ownerRegion_weaken_subset (PacketRequest.overlay_refines_right hRO)) used)) hdB
    rw [derivOutputBackgroundRaw_jet_eq hm T' core hcut ev hspec hPO A_base E_base i l' sign
      ⟨l.castSucc, α⟩ word z]
    exact hB.trans ((loss_scaled_le hX hlo hM1).trans (le_of_eq (by ring)))
  · intro sign l l' hjl word hw hzl
    have hzl := (A_base.test i).weaken_domain_subset (PacketRequest.overlay_refines_right hRO) hzl
    have hJnn : 0 ≤ (A_base.test i).path.joinCost j z.re :=
      joinCost_nonneg_on_room (A_base.test i) sign l j hzl
    have hX : 0 ≤ eta * (A_base.test i).path.joinCost j z.re + c :=
      add_nonneg (mul_nonneg heta hJnn) hc
    have hB := hJ3 sign l l' hjl word (hder hw) hzl
    rw [derivOutputBackground_jet_eq hm T' core hcut ev hspec hPO A_base E_base i sign l l' word z]
    exact hB.trans ((loss_scaled_le hX hlo hM1).trans (le_of_eq (by ring)))
  · intro sign l l' hjl hll hzl
    have hzl := (A_base.test i).weaken_domain_subset (PacketRequest.overlay_refines_right hRO) hzl
    have hJnn : 0 ≤ (A_base.test i).path.joinCost j z.re :=
      joinCost_nonneg_on_room (A_base.test i) sign l j hzl
    have hX : 0 ≤ eta * (A_base.test i).path.joinCost j z.re + c :=
      add_nonneg (mul_nonneg heta hJnn) hc
    exact (hJ4 sign l l' hjl hll hzl).trans ((loss_scaled_le hX hlo hM1).trans (le_of_eq (by ring)))

end Hilbert16.IndependentDerivatives
