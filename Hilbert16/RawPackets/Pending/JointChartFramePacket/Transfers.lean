import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.NumericalChartFrameControl
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.RealLiftFormulaDomains
import Hilbert16.Blueprint.Pending.RealLiftFormulaLocal
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RealLiftFiniteBoundsCopies
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.Pending.RefinesTrans
import Hilbert16.RawPackets.JointFrameCore
import Hilbert16.RawPackets.Pending.ChartFrameEvaluation
/-! # Transfers between the context core and the joint frame core, and along rerooming -/

noncomputable section
namespace Hilbert16.RawPackets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-! ### 1. Reroom transport (fixed core `C`, changing only `ordinary` and `minimumSideWeight`) -/

/-- A request with its ordinary room replaced by `O` and its minimal side weight raised to `w`. -/
def reroom (W : PacketRequest m n k b) (O : OrdinaryRoom n b) (w : ℝ) :
    PacketRequest m n k b :=
  { W with
    ordinary := O
    minimumSideWeight := max W.minimumSideWeight w
    minimumSideWeight_positive := lt_max_of_lt_left W.minimumSideWeight_positive }

theorem refines_reroom (W : PacketRequest m n k b) {O : OrdinaryRoom n b}
    (hs : O.smaller ⊆ W.ordinary.smaller) (hl : O.larger ⊆ W.ordinary.larger) (w : ℝ) :
    W.Refines (reroom W O w) :=
  ⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, le_max_left _ _, fun _ => le_rfl,
    fun _ h => h, subset_rfl, le_rfl, le_rfl, le_rfl, hs, hl, fun _ h => h⟩

/-- A plan with its working room replaced by a room inside the old one and its minimal side weight
raised, as a plan of the request on the joint core: the items, truncations and controls are the old
plan's.
See 03-separation.tex:91–112 and 04-calculus.tex:34–39,46–57,73–77. -/
def roomPlan {β : Type} [Fintype β] (C₀ : PacketCore Tag F n b)
    (M : β → PacketCore Tag F n b) (R : PacketRequest m n k b)
    (P : PlannedPacketRequest C₀ R) (O : OrdinaryRoom n b)
    (hs : O.smaller ⊆ P.working.ordinary.smaller) (hl : O.larger ⊆ P.working.ordinary.larger)
    (w : ℝ) : PlannedPacketRequest (jointFrameCore C₀ M) R where
  working := reroom P.working O w
  refines := packetRequest_refines_trans P.refines (refines_reroom P.working hs hl w)
  comparisons := P.comparisons
  comparisons_clockFree := P.comparisons_clockFree
  buffer_requests := P.buffer_requests
  safe_interval := P.safe_interval
  collar_window := P.collar_window
  truncation := P.truncation
  truncation_terms := P.truncation_terms
  child_use := P.child_use
  backgroundTruncation := P.backgroundTruncation
  backgroundTruncation_terms := P.backgroundTruncation_terms
  background_child_use := P.background_child_use

def reroomTestDown {W : PacketRequest m n k b} {O : OrdinaryRoom n b} {w : ℝ}
    (T : PacketTest F n b (reroom W O w)) (hl : O.larger ⊆ W.ordinary.larger) :
    PacketTest F n b W :=
  { T with
    side_weight_guard := (le_max_left _ _).trans T.side_weight_guard
    full_ordinary_range := fun sign j z hz _ =>
      ⟨(T.room_ordinary_range hz).1, hl (T.room_ordinary_range hz).2⟩ }

def reroomTestUp {W : PacketRequest m n k b} {O : OrdinaryRoom n b} {w : ℝ}
    (T : PacketTest F n b W)
    (hdom : ∀ sign j z, z ∈ (T.geometry.room sign j).domain →
      z ∈ T.ordinary.domain ∧ T.ordinary.value z ∈ O.larger)
    (hsw : max W.minimumSideWeight w ≤ T.geometry.sideWeight) :
    PacketTest F n b (reroom W O w) :=
  { T with
    side_weight_guard := hsw
    full_ordinary_range := fun sign j z hz _ => hdom sign j z hz }

def reroomFamilyDown {W : PacketRequest m n k b} {O : OrdinaryRoom n b} {w : ℝ} {ι : Type}
    (A : ControlledPacketTests F b (reroom W O w) ι) (hl : O.larger ⊆ W.ordinary.larger) :
    ControlledPacketTests F b W ι :=
  { A with test := fun i => reroomTestDown (A.test i) hl }

def reroomFamilyUp {W : PacketRequest m n k b} {O : OrdinaryRoom n b} {w : ℝ} {ι : Type}
    (A : ControlledPacketTests F b W ι)
    (hdom : ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain →
      z ∈ (A.test i).ordinary.domain ∧ (A.test i).ordinary.value z ∈ O.larger)
    (hsw : ∀ i, max W.minimumSideWeight w ≤ (A.test i).geometry.sideWeight) :
    ControlledPacketTests F b (reroom W O w) ι :=
  { A with test := fun i => reroomTestUp (A.test i) (hdom i) (hsw i) }

def reroomFlagEvalDown {C : PacketCore Tag F n b} {W : PacketRequest m n k b}
    {O : OrdinaryRoom n b} {w : ℝ} {T : PacketTest F n b (reroom W O w)}
    (hl : O.larger ⊆ W.ordinary.larger) (E : PacketFlagEvaluation C T) :
    PacketFlagEvaluation C (reroomTestDown T hl) :=
  { E with }

def reroomFlagAtomEvalDown {C : PacketCore Tag F n b} {W : PacketRequest m n k b}
    {O : OrdinaryRoom n b} {w : ℝ} {T : PacketTest F n b (reroom W O w)}
    (hl : O.larger ⊆ W.ordinary.larger) (E : PacketFlagAtomEvaluation C T) :
    PacketFlagAtomEvaluation C (reroomTestDown T hl) :=
  { E with }

def reroomEvalDown {C : PacketCore Tag F n b} {W : PacketRequest m n k b}
    {O : OrdinaryRoom n b} {w : ℝ} {T : PacketTest F n b (reroom W O w)}
    (hl : O.larger ⊆ W.ordinary.larger) (E : PacketEvaluation C T) :
    PacketEvaluation C (reroomTestDown T hl) :=
  { E with }

def reroomEvalFromDown {C : PacketCore Tag F n b} {W : PacketRequest m n k b}
    {O : OrdinaryRoom n b} {w : ℝ} {T : PacketTest F n b (reroom W O w)}
    (hl : O.larger ⊆ W.ordinary.larger) (E : PacketEvaluation C (reroomTestDown T hl)) :
    PacketEvaluation C T :=
  { E with }

def reroomEvalUp {C : PacketCore Tag F n b} {W : PacketRequest m n k b}
    {O : OrdinaryRoom n b} {w : ℝ} {T : PacketTest F n b W}
    (hdom : ∀ sign j z, z ∈ (T.geometry.room sign j).domain →
      z ∈ T.ordinary.domain ∧ T.ordinary.value z ∈ O.larger)
    (hsw : max W.minimumSideWeight w ≤ T.geometry.sideWeight)
    (E : PacketEvaluation C T) :
    PacketEvaluation C (reroomTestUp T hdom hsw) :=
  { E with }

def reroomUniformBoundsFromDown {C : PacketCore Tag F n b} {W : PacketRequest m n k b}
    {O : OrdinaryRoom n b} {w : ℝ} {ι : Type}
    {A : ControlledPacketTests F b (reroom W O w) ι} (hl : O.larger ⊆ W.ordinary.larger)
    {E : ∀ i, PacketEvaluation C ((reroomFamilyDown A hl).test i)}
    (B : UniformPacketBounds (reroomFamilyDown A hl) E) :
    UniformPacketBounds A (fun i => reroomEvalFromDown hl (E i)) :=
  { B with
    safe_columns := fun i a ha hr => (B.safe_columns i a ha hr).imp
      fun _ hu => ⟨hu.1, ⟨hu.2.1, hu.2.2, hu.2.3, hu.2.4⟩⟩
    transition := fun t ht =>
      { B.transition t ht with evaluation := fun i => { (B.transition t ht).evaluation i with } }
    sources := fun i sign j a ha word hw dir =>
      { B.sources i sign j a ha word hw dir with
        source := fun q => { (B.sources i sign j a ha word hw dir).source q with } } }

def reroomDiffBoundsFromDown {C : PacketCore Tag F n b} {W : PacketRequest m n k b}
    {O : OrdinaryRoom n b} {w : ℝ} {ι : Type}
    {A : ControlledPacketTests F b (reroom W O w) ι} (hl : O.larger ⊆ W.ordinary.larger)
    {E : ∀ i, PacketEvaluation C ((reroomFamilyDown A hl).test i)}
    (B : DifferentiatedPacketBounds (reroomFamilyDown A hl) E) :
    DifferentiatedPacketBounds A (fun i => reroomEvalFromDown hl (E i)) :=
  { B with
    toUniformPacketBounds := reroomUniformBoundsFromDown hl B.toUniformPacketBounds
    fixedSourceLossData := {
      normalization := fun i sign r hr => { B.normalization i sign r hr with }
      joinWeight := B.joinWeight
      joinWeight_nonnegative := B.joinWeight_nonnegative
      joinReserve := B.joinReserve
      joinReserve_positive := B.joinReserve_positive
      joinReserve_lt_one := B.joinReserve_lt_one
      join_precision_room := fun src => B.join_precision_room { src with }
    }
    sourceLossEvent := by
      intro eta heta
      obtain ⟨K₀, H₀, hfamily, htail⟩ := B.sourceLossEvent eta heta
      refine ⟨K₀, H₀, hfamily, ?_⟩
      intro K H hK hH
      obtain ⟨hK0, hbounds⟩ := htail K H hK hH
      refine ⟨hK0, ?_⟩
      intro hbase
      have hB := hbounds hbase
      exact {
        cost_large := fun src => hB.cost_large { src with }
        cutoff_raw_loss := fun src => hB.cutoff_raw_loss { src with }
        cutoff_background_raw_loss := fun src => hB.cutoff_background_raw_loss { src with }
        cutoff_background_loss := fun src => hB.cutoff_background_loss { src with }
        cutoff_rule_loss := fun src => hB.cutoff_rule_loss { src with }
        cutoff_normalization_loss := fun src => hB.cutoff_normalization_loss { src with }
        cutoff_scale_loss := fun src => hB.cutoff_scale_loss { src with }
        join_normalization_loss := fun src => hB.join_normalization_loss { src with }
        later_join_normalization_loss := fun src => hB.later_join_normalization_loss { src with }
        join_factor_loss := fun src => hB.join_factor_loss { src with }
      }
    background_transition := fun l sign j t ht hmatch =>
      { B.background_transition l sign j t ht hmatch with
        evaluation := fun i => { (B.background_transition l sign j t ht hmatch).evaluation i with } }
    background_label_transition := fun l sign j α t ht hα hreq =>
      { B.background_label_transition l sign j α t ht hα hreq with
        evaluation := fun i =>
          { (B.background_label_transition l sign j α t ht hα hreq).evaluation i with } } }

theorem reroomCrossControlFromDown {C : PacketCore Tag F n b} {W : PacketRequest m n k b}
    {O : OrdinaryRoom n b} {w : ℝ} {ι : Type}
    {A : ControlledPacketTests F b (reroom W O w) ι} (hl : O.larger ⊆ W.ordinary.larger)
    {E : ∀ i, PacketEvaluation C ((reroomFamilyDown A hl).test i)}
    {D : DifferentiatedPacketBounds (reroomFamilyDown A hl) E}
    (h : ChartFrameCrossControl (reroomFamilyDown A hl) D) :
    ChartFrameCrossControl A (reroomDiffBoundsFromDown hl D) := by
  obtain ⟨⟨ℓₑ, cₑ, h1, h2⟩, hscale⟩ := h
  exact ⟨⟨ℓₑ, cₑ, fun s => h1 { s with }, fun s => h2 { s with }⟩, hscale⟩

def reroomUniformBoundsUp {C : PacketCore Tag F n b} {W : PacketRequest m n k b}
    {O : OrdinaryRoom n b} {w : ℝ} {ι : Type}
    {A : ControlledPacketTests F b W ι}
    (hdom : ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain →
      z ∈ (A.test i).ordinary.domain ∧ (A.test i).ordinary.value z ∈ O.larger)
    (hsw : ∀ i, max W.minimumSideWeight w ≤ (A.test i).geometry.sideWeight)
    {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : UniformPacketBounds A E) :
    UniformPacketBounds (reroomFamilyUp A hdom hsw)
      (fun i => reroomEvalUp (hdom i) (hsw i) (E i)) :=
  { B with
    safe_columns := fun i a ha hr => (B.safe_columns i a ha hr).imp
      fun _ hu => ⟨hu.1, ⟨hu.2.1, hu.2.2, hu.2.3, hu.2.4⟩⟩
    transition := fun t ht =>
      { B.transition t ht with evaluation := fun i => { (B.transition t ht).evaluation i with } }
    sources := fun i sign j a ha word hw dir =>
      { B.sources i sign j a ha word hw dir with
        source := fun q => { (B.sources i sign j a ha word hw dir).source q with } } }

def reroomDiffBoundsUp {C : PacketCore Tag F n b} {W : PacketRequest m n k b}
    {O : OrdinaryRoom n b} {w : ℝ} {ι : Type}
    {A : ControlledPacketTests F b W ι}
    (hdom : ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain →
      z ∈ (A.test i).ordinary.domain ∧ (A.test i).ordinary.value z ∈ O.larger)
    (hsw : ∀ i, max W.minimumSideWeight w ≤ (A.test i).geometry.sideWeight)
    {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : DifferentiatedPacketBounds A E) :
    DifferentiatedPacketBounds (reroomFamilyUp A hdom hsw)
      (fun i => reroomEvalUp (hdom i) (hsw i) (E i)) :=
  { B with
    toUniformPacketBounds := reroomUniformBoundsUp hdom hsw B.toUniformPacketBounds
    fixedSourceLossData := {
      normalization := fun i sign r hr => { B.normalization i sign r hr with }
      joinWeight := B.joinWeight
      joinWeight_nonnegative := B.joinWeight_nonnegative
      joinReserve := B.joinReserve
      joinReserve_positive := B.joinReserve_positive
      joinReserve_lt_one := B.joinReserve_lt_one
      join_precision_room := fun src => B.join_precision_room { src with }
    }
    sourceLossEvent := by
      intro eta heta
      obtain ⟨K₀, H₀, hfamily, htail⟩ := B.sourceLossEvent eta heta
      refine ⟨K₀, H₀, hfamily, ?_⟩
      intro K H hK hH
      obtain ⟨hK0, hbounds⟩ := htail K H hK hH
      refine ⟨hK0, ?_⟩
      intro hbase
      have hB := hbounds hbase
      exact {
        cost_large := fun src => hB.cost_large { src with }
        cutoff_raw_loss := fun src => hB.cutoff_raw_loss { src with }
        cutoff_background_raw_loss := fun src => hB.cutoff_background_raw_loss { src with }
        cutoff_background_loss := fun src => hB.cutoff_background_loss { src with }
        cutoff_rule_loss := fun src => hB.cutoff_rule_loss { src with }
        cutoff_normalization_loss := fun src => hB.cutoff_normalization_loss { src with }
        cutoff_scale_loss := fun src => hB.cutoff_scale_loss { src with }
        join_normalization_loss := fun src => hB.join_normalization_loss { src with }
        later_join_normalization_loss := fun src => hB.later_join_normalization_loss { src with }
        join_factor_loss := fun src => hB.join_factor_loss { src with }
      }
    background_transition := fun l sign j t ht hmatch =>
      { B.background_transition l sign j t ht hmatch with
        evaluation := fun i => { (B.background_transition l sign j t ht hmatch).evaluation i with } }
    background_label_transition := fun l sign j α t ht hα hreq =>
      { B.background_label_transition l sign j α t ht hα hreq with
        evaluation := fun i =>
          { (B.background_label_transition l sign j α t ht hα hreq).evaluation i with } } }

theorem reroomLabelGrowthUp {C : PacketCore Tag F n b} {W L : PacketRequest m n k b}
    {O : OrdinaryRoom n b} {w K : ℝ} {ι : Type}
    {A : ControlledPacketTests F b W ι}
    (hdom : ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain →
      z ∈ (A.test i).ordinary.domain ∧ (A.test i).ordinary.value z ∈ O.larger)
    (hsw : ∀ i, max W.minimumSideWeight w ≤ (A.test i).geometry.sideWeight)
    {E : ∀ i, PacketEvaluation C (A.test i)}
    (h : PacketLabelGrowth A E L K) :
    PacketLabelGrowth (reroomFamilyUp A hdom hsw)
      (fun i => reroomEvalUp (hdom i) (hsw i) (E i)) L K :=
  let ⟨H, hH, G⟩ := h
  ⟨H, hH, ⟨G.1, G.2, G.3, G.4⟩⟩

/-! ### 2. Core transport (`C₀ ↔ jointFrameCore C₀ M`, keeping `R`, `T`, `A` fixed) -/

section JointCoreTransport

variable {β : Type} [Fintype β] {C₀ : PacketCore Tag F n b} {M : β → PacketCore Tag F n b}
  {R : PacketRequest m n k b} {T : PacketTest F n b R} {ι : Type}
  {A : ControlledPacketTests F b R ι}

def flagEvalToJoint (E : PacketFlagEvaluation C₀ T) :
    PacketFlagEvaluation (jointFrameCore C₀ M) T :=
  { E with }

def flagEvalOfJoint (E : PacketFlagEvaluation (jointFrameCore C₀ M) T) :
    PacketFlagEvaluation C₀ T :=
  { E with }

def flagAtomEvalOfJoint (E : PacketFlagAtomEvaluation (jointFrameCore C₀ M) T) :
    PacketFlagAtomEvaluation C₀ T :=
  { E with }

def evalToJoint (E : PacketEvaluation C₀ T) :
    PacketEvaluation (jointFrameCore C₀ M) T :=
  { E with }

def evalOfJoint (E : PacketEvaluation (jointFrameCore C₀ M) T) :
    PacketEvaluation C₀ T :=
  { E with }

def atomToJoint : PacketAtom C₀ → PacketAtom (jointFrameCore C₀ M)
  | .raw sign label => .raw sign label
  | .backgroundRaw node sign label => .backgroundRaw node sign label
  | .background sign band node => .background sign band node
  | .logarithm sign band node => .logarithm sign band node
  | .cutoff c => .cutoff c

def atomOfJoint : PacketAtom (jointFrameCore C₀ M) → PacketAtom C₀
  | .raw sign label => .raw sign label
  | .backgroundRaw node sign label => .backgroundRaw node sign label
  | .background sign band node => .background sign band node
  | .logarithm sign band node => .logarithm sign band node
  | .cutoff c => .cutoff c

private theorem atomOfJoint_toJoint (a : PacketAtom C₀) :
    (atomOfJoint (M := M) (atomToJoint a)) = a := by
  cases a <;> rfl

private theorem atomToJoint_domain (E : PacketEvaluation C₀ T) (a : PacketAtom C₀) :
    (atomToJoint (M := M) a).domain (evalToJoint E) = a.domain E := by
  cases a <;> rfl

def formulaToJoint : PacketFormula C₀ → PacketFormula (jointFrameCore C₀ M)
  | .constant c => .constant c
  | .coordinate j => .coordinate j
  | .atom a => .atom (atomToJoint a)
  | .add f g => .add (formulaToJoint f) (formulaToJoint g)
  | .mul f g => .mul (formulaToJoint f) (formulaToJoint g)
  | .inv f => .inv (formulaToJoint f)
  | .exp f => .exp (formulaToJoint f)
  | .differentiate slot f => .differentiate slot (formulaToJoint f)

private theorem formulaToJoint_atoms (f : PacketFormula C₀) :
    (formulaToJoint (M := M) f).atoms = f.atoms.map atomToJoint := by
  induction f <;> simp [formulaToJoint, PacketFormula.atoms, *]

private theorem mem_atoms_formulaToJoint (a : PacketAtom (jointFrameCore C₀ M))
    (f : PacketFormula C₀) (ha : a ∈ (formulaToJoint (M := M) f).atoms) :
    atomOfJoint a ∈ f.atoms := by
  rw [formulaToJoint_atoms] at ha
  obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.1 ha
  rwa [atomOfJoint_toJoint]

private theorem eval_formulaToJoint (v₀ : PacketAtom C₀ → ComplexSpace (n + k) → ℂ)
    (f : PacketFormula C₀) (x : ComplexSpace (n + k)) :
    (formulaToJoint (M := M) f).eval (fun a => v₀ (atomOfJoint a)) x = f.eval v₀ x := by
  induction f generalizing x with
  | constant _ => rfl
  | coordinate _ => rfl
  | atom a => dsimp [formulaToJoint, PacketFormula.eval]; rw [atomOfJoint_toJoint]
  | add f g ihf ihg => simp [formulaToJoint, PacketFormula.eval, ihf, ihg]
  | mul f g ihf ihg => simp [formulaToJoint, PacketFormula.eval, ihf, ihg]
  | inv f ih => simp [formulaToJoint, PacketFormula.eval, ih]
  | exp f ih => simp [formulaToJoint, PacketFormula.eval, ih]
  | differentiate _ f ih => simp [formulaToJoint, PacketFormula.eval, funext ih]

private theorem regularAt_formulaToJoint (v₀ : PacketAtom C₀ → ComplexSpace (n + k) → ℂ)
    (f : PacketFormula C₀) (x : ComplexSpace (n + k)) :
    (formulaToJoint (M := M) f).RegularAt (fun a => v₀ (atomOfJoint a)) x ↔
      f.RegularAt v₀ x := by
  induction f with
  | constant _ => rfl
  | coordinate _ => rfl
  | atom _ => rfl
  | add f g ihf ihg => exact and_congr ihf ihg
  | mul f g ihf ihg => exact and_congr ihf ihg
  | inv f ih => exact and_congr ih (by rw [eval_formulaToJoint])
  | exp f ih => exact ih
  | differentiate _ f ih => exact ih

def formulaEvalToJoint {E : PacketEvaluation C₀ T} {f : PacketFormula C₀} {D : Set ℂ}
    (V : FormulaEvaluation E f D) :
    FormulaEvaluation (evalToJoint (M := M) E) (formulaToJoint f) D where
  atom_domains := fun a ha => by
    rw [formulaToJoint_atoms] at ha
    obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.1 ha
    rw [atomToJoint_domain]
    exact V.atom_domains a₀ ha₀
  jet := V.jet
  local_formula := fun z hz => by
    obtain ⟨W, v, hW, hzW, hreps, hreg, hjet⟩ := V.local_formula z hz
    refine ⟨W, fun a => v (atomOfJoint a), hW, hzW, ?_,
      fun x hx => (regularAt_formulaToJoint v f x).2 (hreg x hx),
      fun word => by rw [hjet word, funext (eval_formulaToJoint v f)]⟩
    intro a ha
    have ha₀ := mem_atoms_formulaToJoint a f ha
    cases a <;> exact Exists.elim (hreps _ ha₀) fun r ⟨ht, hd, hv⟩ => ⟨r, ht, hd, hv⟩

private theorem formulaToJoint_sum (fs : List (PacketFormula C₀)) :
    formulaToJoint (M := M) (PacketFormula.sum fs) =
      PacketFormula.sum (fs.map formulaToJoint) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change PacketFormula.add (formulaToJoint f) (formulaToJoint (PacketFormula.sum fs)) =
      PacketFormula.add (formulaToJoint f) (PacketFormula.sum (fs.map formulaToJoint))
    rw [ih]

private theorem formulaToJoint_named :
    (∀ sign j ν,
      formulaToJoint (M := M) (PacketFormula.normalization (C := C₀) sign j ν) =
        PacketFormula.normalization (C := jointFrameCore C₀ M) sign j ν) ∧
    (∀ sign j α terms,
      formulaToJoint (M := M) (PacketFormula.transition (C := C₀) sign j α terms) =
        PacketFormula.transition (C := jointFrameCore C₀ M) sign j α terms) ∧
    (∀ l sign j terms,
      formulaToJoint (M := M) (PacketFormula.backgroundTransition (C := C₀) l sign j terms) =
        PacketFormula.backgroundTransition (C := jointFrameCore C₀ M) l sign j terms) ∧
    (∀ l sign j α terms,
      formulaToJoint (M := M)
          (PacketFormula.backgroundLabelTransition (C := C₀) l sign j α terms) =
        PacketFormula.backgroundLabelTransition (C := jointFrameCore C₀ M) l sign j α terms) := by
  refine ⟨fun sign j ν => ?_, fun sign j α terms => ?_, fun l sign j terms => ?_,
    fun l sign j α terms => ?_⟩
  · unfold PacketFormula.normalization
    change PacketFormula.exp (formulaToJoint (PacketFormula.sum _)) = _
    rw [formulaToJoint_sum, List.map_ofFn]; rfl
  · unfold PacketFormula.transition PacketFormula.sub PacketFormula.neg
    change PacketFormula.add _ (PacketFormula.mul _ (formulaToJoint (PacketFormula.sum _))) = _
    rw [formulaToJoint_sum, List.map_map]; rfl
  · unfold PacketFormula.backgroundTransition PacketFormula.sub PacketFormula.neg
    change PacketFormula.add _ (PacketFormula.mul _ (formulaToJoint (PacketFormula.sum _))) = _
    rw [formulaToJoint_sum, List.map_map]; rfl
  · unfold PacketFormula.backgroundLabelTransition PacketFormula.sub PacketFormula.neg
    change PacketFormula.add _ (PacketFormula.mul _ (formulaToJoint (PacketFormula.sum _))) = _
    rw [formulaToJoint_sum, List.map_map]; rfl

def mechanismToJoint {j : Fin m} :
    SourceMechanism C₀ j → SourceMechanism (jointFrameCore C₀ M) j
  | .cutoff c node earlier dependent child_later cosineNode later =>
      .cutoff c node earlier dependent child_later cosineNode later
  | .join node earlier => .join node earlier

def mechanismOfJoint {j : Fin m} :
    SourceMechanism (jointFrameCore C₀ M) j → SourceMechanism C₀ j
  | .cutoff c node earlier dependent child_later cosineNode later =>
      .cutoff c node earlier dependent child_later cosineNode later
  | .join node earlier => .join node earlier

private theorem mechanismToJoint_region_baseline (E : PacketEvaluation C₀ T)
    (sign : Bool) {j : Fin m} (s : SourceMechanism C₀ j) :
    (mechanismToJoint (M := M) s).region (evalToJoint E) sign = s.region E sign ∧
      (mechanismToJoint (M := M) s).baseline sign T = s.baseline sign T := by
  cases s with
  | cutoff _ _ _ _ _ cos _ => cases cos <;> exact ⟨rfl, rfl⟩
  | join _ _ => exact ⟨rfl, rfl⟩

private theorem mechanismToJoint_indices {j : Fin m} (s : SourceMechanism C₀ j) :
    mechanismOfJoint (mechanismToJoint (M := M) s) = s ∧
      (mechanismToJoint (M := M) s).joinIndex = s.joinIndex := by
  cases s <;> exact ⟨rfl, rfl⟩

def packetSourceToJoint {E : PacketEvaluation C₀ T} {sign : Bool} {j : Fin m}
    {H : RateThreshold m} (S : PacketSource E sign j H) :
    PacketSource (evalToJoint (M := M) E) sign j H where
  mechanism := mechanismToJoint S.mechanism
  value := S.value
  support := (mechanismToJoint_region_baseline (M := M) E sign S.mechanism).1.symm ▸ S.support
  cost := S.cost
  costLower := S.costLower
  costLower_positive := S.costLower_positive
  cost_comparison := fun z hz hr hv =>
    (mechanismToJoint_region_baseline (M := M) E sign S.mechanism).2.symm ▸
      S.cost_comparison z hz hr hv
  cost_positive := S.cost_positive
  prefactor := S.prefactor
  prefactor_positive := S.prefactor_positive
  precision := S.precision
  precision_positive := S.precision_positive
  estimate := S.estimate

def sourceDecompToJoint {E : PacketEvaluation C₀ T} {sign : Bool} {j : Fin m}
    {a : PacketAtom (jointFrameCore C₀ M)}
    {word : List (ComplexDerivativeSlot (n + k))} {direction : DefectDirection (n + k)}
    {H : RateThreshold m}
    (S : SourceDecomposition E sign j (atomOfJoint a) word direction H) :
    SourceDecomposition (evalToJoint (M := M) E) sign j a word direction H where
  count := S.count
  source := fun q => packetSourceToJoint (S.source q)
  atom_domain := by
    have hdom : a.domain (evalToJoint (M := M) E) = (atomOfJoint a).domain E := by
      cases a <;> rfl
    rw [hdom]
    intro z hz
    exact S.atom_domain (by cases a <;> exact hz)
  exact_sum := fun z hz => by
    have hdef : liftedDefect (a.evaluation (evalToJoint (M := M) E)) word direction =
        liftedDefect ((atomOfJoint a).evaluation E) word direction := by
      cases a <;> rfl
    rw [hdef]; exact S.exact_sum z (by cases a <;> exact hz)
  root_count := S.root_count

private theorem requestedSourceObject_ofJoint (sign : Bool) (j : Fin m)
    (a : PacketAtom (jointFrameCore C₀ M)) :
    RequestedSourceObject R sign j (atomOfJoint a) ↔ RequestedSourceObject R sign j a := by
  cases a with
  | raw s lab =>
    simp only [atomOfJoint, RequestedSourceObject, PacketAtom.raw.injEq, reduceCtorEq, false_and,
      exists_false, or_false]
  | backgroundRaw node s lab =>
    simp only [atomOfJoint, RequestedSourceObject, PacketAtom.backgroundRaw.injEq, reduceCtorEq,
      false_and, exists_false, false_or]
  | background s band node =>
    simp only [atomOfJoint, RequestedSourceObject, PacketAtom.background.injEq, reduceCtorEq,
      false_and, exists_false, false_or, or_false]
  | logarithm s band node =>
    simp only [atomOfJoint, RequestedSourceObject, reduceCtorEq, false_and, exists_false, or_self]
  | cutoff c =>
    simp only [atomOfJoint, RequestedSourceObject, reduceCtorEq, false_and, exists_false, or_self]

def uniformTransitionToJoint {E : ∀ i, PacketEvaluation C₀ (A.test i)}
    {t : TransitionRequest m} {H : RateThreshold m} {K : ℝ}
    (U : UniformTransition A E t H K) :
    UniformTransition A (fun i => evalToJoint (M := M) (E i)) t H K where
  truncation := U.truncation
  truncation_terms := U.truncation_terms
  evaluation := fun i => (formulaEvalToJoint (U.evaluation i)).withFormula
    (formulaToJoint_named.2.1 t.sign t.band t.prefixValues U.truncation.terms.toList)
  estimate := U.estimate

def uniformBgTransitionToJoint {E : ∀ i, PacketEvaluation C₀ (A.test i)}
    {l : Fin m} {sign : Bool} {j : Fin m} {B : ℝ} {H : RateThreshold m} {K : ℝ}
    (U : UniformBackgroundTransition A E l sign j B H K) :
    UniformBackgroundTransition A (fun i => evalToJoint (M := M) (E i)) l sign j B H K where
  truncation := U.truncation
  cutoff_positive := U.cutoff_positive
  truncation_terms := U.truncation_terms
  evaluation := fun i => (formulaEvalToJoint (U.evaluation i)).withFormula
    (formulaToJoint_named.2.2.1 l sign j U.truncation.terms.toList)
  estimate := U.estimate
  zero_child := U.zero_child

def uniformBgLabelTransitionToJoint {E : ∀ i, PacketEvaluation C₀ (A.test i)}
    {l : Fin m} {sign : Bool} {j : Fin m} {α : Space j.val} {B : ℝ} {H : RateThreshold m} {K : ℝ}
    (U : UniformBackgroundLabelTransition A E l sign j α B H K) :
    UniformBackgroundLabelTransition A (fun i => evalToJoint (M := M) (E i))
      l sign j α B H K where
  truncation := U.truncation
  truncation_terms := U.truncation_terms
  evaluation := fun i => (formulaEvalToJoint (U.evaluation i)).withFormula
    (formulaToJoint_named.2.2.2 l sign j α U.truncation.terms.toList)
  estimate := U.estimate

theorem safeColumnToJoint {E : PacketEvaluation C₀ T} {H : RateThreshold m} {K u : ℝ}
    (S : SafeColumn E H K u) :
    SafeColumn (evalToJoint (M := M) E) H K u where
  growth := S.growth
  entering := S.entering
  background_growth := S.background_growth
  background_entering := S.background_entering

def uniformBoundsToJoint {E : ∀ i, PacketEvaluation C₀ (A.test i)}
    (B : UniformPacketBounds A E) :
    UniformPacketBounds A (fun i => evalToJoint (M := M) (E i)) where
  constant := B.constant
  constant_positive := B.constant_positive
  threshold := B.threshold
  threshold_expressions := B.threshold_expressions
  comparisons_diverge := B.comparisons_diverge
  coverage := B.coverage
  raw_growth := B.raw_growth
  side_growth := B.side_growth
  background_raw_growth := B.background_raw_growth
  background_raw_side := B.background_raw_side
  background_jets := B.background_jets
  safe_columns := fun i a ha hready => (B.safe_columns i a ha hready).imp
    fun _ hu => ⟨hu.1, safeColumnToJoint hu.2⟩
  transition := fun t ht => uniformTransitionToJoint (B.transition t ht)
  joinPrecision := B.joinPrecision
  joinPrecision_positive := B.joinPrecision_positive
  fringePrecision := B.fringePrecision
  fringePrecision_positive := B.fringePrecision_positive
  background_join := B.background_join
  background_fringe := B.background_fringe
  sourceCount := B.sourceCount
  sourcePrecision := B.sourcePrecision
  sourcePrecision_positive := B.sourcePrecision_positive
  sources := fun i sign j a ha word hw direction =>
    sourceDecompToJoint (B.sources i sign j (atomOfJoint a)
      ((requestedSourceObject_ofJoint sign j a).2 ha) word hw direction)
  source_count := fun i sign j a ha word hw direction =>
    B.source_count i sign j (atomOfJoint a)
      ((requestedSourceObject_ofJoint sign j a).2 ha) word hw direction
  source_precision := fun i sign j a ha word hw direction q =>
    B.source_precision i sign j (atomOfJoint a)
      ((requestedSourceObject_ofJoint sign j a).2 ha) word hw direction q
  source_prefactor := fun i sign j a ha word hw direction q =>
    B.source_prefactor i sign j (atomOfJoint a)
      ((requestedSourceObject_ofJoint sign j a).2 ha) word hw direction q
  source_cost_lower := fun i sign j a ha word hw direction q =>
    B.source_cost_lower i sign j (atomOfJoint a)
      ((requestedSourceObject_ofJoint sign j a).2 ha) word hw direction q

def sourceIndexOfJoint {E : ∀ i, PacketEvaluation C₀ (A.test i)}
    {B : UniformPacketBounds A E}
    (s : PacketSourceIndex (uniformBoundsToJoint (M := M) B)) : PacketSourceIndex B where
  member := s.member
  sign := s.sign
  band := s.band
  atom := atomOfJoint s.atom
  requested := (requestedSourceObject_ofJoint s.sign s.band s.atom).2 s.requested
  word := s.word
  word_requested := s.word_requested
  direction := s.direction
  index := s.index

/-- The extra frame entries change neither the atom demand nor the source value.
Source: 03-separation.tex:115–147,174–205 and 04-calculus.tex:101–109,407–429. -/
private theorem sourceIndexOfJoint_active {E : ∀ i, PacketEvaluation C₀ (A.test i)}
    {B : UniformPacketBounds A E}
    (s : PacketSourceIndex (uniformBoundsToJoint (M := M) B)) :
    (sourceIndexOfJoint (M := M) s).active = s.active := by
  have eq : (A.test s.member).sourceRegion B.threshold s.sign s.band (atomOfJoint s.atom) =
      (A.test s.member).sourceRegion B.threshold s.sign s.band s.atom := by
    cases s.atom <;> rfl
  change {z ∈ (A.test s.member).sourceRegion B.threshold s.sign s.band (atomOfJoint s.atom) |
    s.term.value z ≠ 0} = _
  rw [eq]
  rfl

private theorem sourceIndexOfJoint_joinIndex {E : ∀ i, PacketEvaluation C₀ (A.test i)}
    {B : UniformPacketBounds A E}
    (s : PacketSourceIndex (uniformBoundsToJoint (M := M) B)) :
    (sourceIndexOfJoint (M := M) s).term.mechanism.joinIndex = s.term.mechanism.joinIndex :=
  (mechanismToJoint_indices (M := M) (sourceIndexOfJoint (M := M) s).term.mechanism).2.symm

private theorem sourceIndexOfJoint_cutoff {E : ∀ i, PacketEvaluation C₀ (A.test i)}
    {B : UniformPacketBounds A E}
    (s : PacketSourceIndex (uniformBoundsToJoint (M := M) B))
    {c : C₀.Cutoff} {r hr hd hl cos hc}
    (hcut : s.term.mechanism =
      SourceMechanism.cutoff (C := jointFrameCore C₀ M) c r hr hd hl cos hc) :
    (sourceIndexOfJoint (M := M) s).term.mechanism =
      SourceMechanism.cutoff (C := C₀) c r hr hd hl cos hc := by
  have h1 : mechanismOfJoint (M := M) s.term.mechanism =
      SourceMechanism.cutoff (C := C₀) c r hr hd hl cos hc := by
    rw [hcut]; rfl
  exact (mechanismToJoint_indices (M := M) (sourceIndexOfJoint (M := M) s).term.mechanism).1.symm.trans h1

def diffBoundsToJoint {E : ∀ i, PacketEvaluation C₀ (A.test i)}
    (B : DifferentiatedPacketBounds A E) :
    DifferentiatedPacketBounds A (fun i => evalToJoint (M := M) (E i)) where
  toUniformPacketBounds := uniformBoundsToJoint B.toUniformPacketBounds
  fixedSourceLossData := {
    normalization := fun i sign r hr => (formulaEvalToJoint (B.normalization i sign r hr)).withFormula
      (formulaToJoint_named.1 sign r.band r.exponent)
    joinWeight := B.joinWeight
    joinWeight_nonnegative := B.joinWeight_nonnegative
    joinReserve := B.joinReserve
    joinReserve_positive := B.joinReserve_positive
    joinReserve_lt_one := B.joinReserve_lt_one
    join_precision_room := fun s j hs => B.join_precision_room (sourceIndexOfJoint (M := M) s) j
      ((sourceIndexOfJoint_joinIndex s).trans hs)
  }
  sourceLossEvent := by
    intro eta heta
    obtain ⟨K₀, H₀, hfamily, htail⟩ := B.sourceLossEvent eta heta
    refine ⟨K₀, H₀, hfamily, ?_⟩
    intro K H hK hH
    obtain ⟨hK0, hbounds⟩ := htail K H hK hH
    refine ⟨hK0, ?_⟩
    intro hbase
    have hB := hbounds hbase
    exact {
      cost_large := fun src => by
        have old := hB.cost_large (sourceIndexOfJoint (M := M) src)
        rw [sourceIndexOfJoint_active] at old
        exact old
      cutoff_raw_loss := fun s hs => by
        have old := hB.cutoff_raw_loss (sourceIndexOfJoint (M := M) s)
          ((sourceIndexOfJoint_joinIndex s).trans hs)
        rw [sourceIndexOfJoint_active] at old
        exact old
      cutoff_background_raw_loss := fun s hs => by
        have old := hB.cutoff_background_raw_loss (sourceIndexOfJoint (M := M) s)
            ((sourceIndexOfJoint_joinIndex s).trans hs)
        rw [sourceIndexOfJoint_active] at old
        exact old
      cutoff_background_loss := fun s hs => by
        have old := hB.cutoff_background_loss (sourceIndexOfJoint (M := M) s)
          ((sourceIndexOfJoint_joinIndex s).trans hs)
        rw [sourceIndexOfJoint_active] at old
        exact old
      cutoff_rule_loss := fun s c r hr hd hl cos hc hcut => by
        have old := hB.cutoff_rule_loss (sourceIndexOfJoint (M := M) s) c r hr hd hl cos hc
            (sourceIndexOfJoint_cutoff s hcut)
        rw [sourceIndexOfJoint_active] at old
        exact old
      cutoff_normalization_loss := fun s hs => by
        have old := hB.cutoff_normalization_loss (sourceIndexOfJoint (M := M) s)
            ((sourceIndexOfJoint_joinIndex s).trans hs)
        rw [sourceIndexOfJoint_active] at old
        exact old
      cutoff_scale_loss := fun s hs => by
        have old := hB.cutoff_scale_loss (sourceIndexOfJoint (M := M) s)
          ((sourceIndexOfJoint_joinIndex s).trans hs)
        rw [sourceIndexOfJoint_active] at old
        exact old
      join_normalization_loss := fun s j hs => by
        have old := hB.join_normalization_loss (sourceIndexOfJoint (M := M) s) j
            ((sourceIndexOfJoint_joinIndex s).trans hs)
        rw [sourceIndexOfJoint_active] at old
        exact old
      later_join_normalization_loss := fun s j hs => by
        have old := hB.later_join_normalization_loss (sourceIndexOfJoint (M := M) s) j
            ((sourceIndexOfJoint_joinIndex s).trans hs)
        rw [sourceIndexOfJoint_active] at old
        exact old
      join_factor_loss := fun s j hs => by
        have old := hB.join_factor_loss (sourceIndexOfJoint (M := M) s) j
          ((sourceIndexOfJoint_joinIndex s).trans hs)
        rw [sourceIndexOfJoint_active] at old
        exact old
    }
  background_transition := fun l sign j t ht hmatch =>
    uniformBgTransitionToJoint (B.background_transition l sign j t ht hmatch)
  background_label_transition := fun l sign j α t ht hα hreq =>
    uniformBgLabelTransitionToJoint (B.background_label_transition l sign j α t ht hα hreq)
  differentiated_background_join := B.differentiated_background_join

theorem labelGrowthToJoint {E : ∀ i, PacketEvaluation C₀ (A.test i)}
    {L : PacketRequest m n k b} {K : ℝ} (h : PacketLabelGrowth A E L K) :
    PacketLabelGrowth A (fun i => evalToJoint (M := M) (E i)) L K :=
  let ⟨H, hH, G⟩ := h
  ⟨H, hH, ⟨G.1, G.2, G.3, G.4⟩⟩

theorem labelGrowth_mono {C : PacketCore Tag F n b} {E : ∀ i, PacketEvaluation C (A.test i)}
    {L : PacketRequest m n k b} {K₁ K₂ : ℝ} (hK : K₁ ≤ K₂) (h : PacketLabelGrowth A E L K₁) :
    PacketLabelGrowth A E L K₂ := by
  obtain ⟨H, hH, G⟩ := h
  refine ⟨H, hH, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i sign j α word hw z hz
    have hpos := ((A.test i).geometry.scale_re_positive le_rfl hz.1.1.1).le
    have hent := (A.test i).path.enteringExceptional_nonnegative j
    exact (G.raw_growth i sign j α word hw z hz).trans
      (add_le_add (mul_le_mul_of_nonneg_right hK hpos) (mul_le_mul_of_nonneg_right hK hent))
  · intro i sign j α word hw z hz hd
    have hpos := ((A.test i).geometry.scale_re_positive le_rfl hz.1.1).le
    exact (G.side_growth i sign j α word hw z hz hd).trans
      (mul_le_mul_of_nonneg_right hK hpos)
  · intro i sign j α l hreq word hw z hz hr hd
    have hpos := ((A.test i).geometry.scale_re_positive le_rfl hz.1).le
    have hent := (A.test i).path.enteringExceptional_nonnegative j
    exact (G.background_raw_growth i sign j α l hreq word hw z hz hr hd).trans
      (add_le_add (mul_le_mul_of_nonneg_right hK hpos) (mul_le_mul_of_nonneg_right hK hent))
  · intro i sign j α l hreq word hw z hz hr hd
    have hpos := ((A.test i).geometry.scale_re_positive le_rfl hz.1).le
    exact (G.background_raw_side i sign j α l hreq word hw z hz hr hd).trans
      (mul_le_mul_of_nonneg_right hK hpos)

theorem enteringCostsToJoint {E : ∀ i, PacketEvaluation C₀ (A.test i)}
    {D : DifferentiatedPacketBounds A E} (h : ChartFrameEnteringCosts A D) :
    ChartFrameEnteringCosts A (diffBoundsToJoint (M := M) D) := by
  obtain ⟨ℓₑ, cₑ, h1, h2⟩ := h
  refine ⟨ℓₑ, cₑ, fun s hs z hz sign j hbelow hfr => ?_,
    fun s j₀ hs z hz sign j hlt hbelow hfr => ?_⟩
  · exact h1 (sourceIndexOfJoint (M := M) s) ((sourceIndexOfJoint_joinIndex s).trans hs)
      z ((sourceIndexOfJoint_active (M := M) (B := D.toUniformPacketBounds) s).symm.subset hz) sign j hbelow hfr
  · exact h2 (sourceIndexOfJoint (M := M) s) j₀ ((sourceIndexOfJoint_joinIndex s).trans hs)
      z ((sourceIndexOfJoint_active (M := M) (B := D.toUniformPacketBounds) s).symm.subset hz) sign j hlt hbelow hfr

theorem scaleDominationToJoint {E : ∀ i, PacketEvaluation C₀ (A.test i)}
    {D : DifferentiatedPacketBounds A E} (h : ChartFrameScaleDomination A D) :
    ChartFrameScaleDomination A (diffBoundsToJoint (M := M) D) :=
  h

theorem crossControlToJoint {E : ∀ i, PacketEvaluation C₀ (A.test i)}
    {D : DifferentiatedPacketBounds A E} (h : ChartFrameCrossControl A D) :
    ChartFrameCrossControl A (diffBoundsToJoint (M := M) D) :=
  ⟨enteringCostsToJoint h.1, scaleDominationToJoint h.2⟩

theorem numericalEnteringCostsToJoint {E : ∀ i, PacketEvaluation C₀ (A.test i)}
    {D : DifferentiatedPacketBounds A E} (h : NumericalChartFrameEnteringCosts A D) :
    NumericalChartFrameEnteringCosts A (diffBoundsToJoint (M := M) D) := by
  intro eta heta
  obtain ⟨K₀, H₀, hfamily, htail⟩ := h eta heta
  refine ⟨K₀, H₀, hfamily, ?_⟩
  intro K H hK hH
  obtain ⟨hK0, hbounds⟩ := htail K H hK hH
  refine ⟨hK0, fun hbase => ?_⟩
  obtain ⟨hcut, hjoin⟩ := hbounds hbase
  refine ⟨fun src hs z hz hr sign j hbelow hfr => ?_,
    fun src j₀ hs z hz hr sign j hlt hbelow hfr => ?_⟩
  · exact hcut (sourceIndexOfJoint (M := M) src)
      ((sourceIndexOfJoint_joinIndex src).trans hs) z ((sourceIndexOfJoint_active (M := M) (B := D.toUniformPacketBounds) src).symm.subset hz) hr sign j hbelow hfr
  · exact hjoin (sourceIndexOfJoint (M := M) src) j₀
      ((sourceIndexOfJoint_joinIndex src).trans hs) z ((sourceIndexOfJoint_active (M := M) (B := D.toUniformPacketBounds) src).symm.subset hz) hr sign j hlt hbelow hfr

theorem numericalScaleDominationToJoint {E : ∀ i, PacketEvaluation C₀ (A.test i)}
    {D : DifferentiatedPacketBounds A E} (h : NumericalChartFrameScaleDomination A D) :
    NumericalChartFrameScaleDomination A (diffBoundsToJoint (M := M) D) :=
  h

theorem numericalCrossControlToJoint {E : ∀ i, PacketEvaluation C₀ (A.test i)}
    {D : DifferentiatedPacketBounds A E} (h : NumericalChartFrameCrossControl A D) :
    NumericalChartFrameCrossControl A (diffBoundsToJoint (M := M) D) :=
  ⟨numericalEnteringCostsToJoint h.1, numericalScaleDominationToJoint h.2⟩

theorem numericalColumnCertificateToJoint {Cr : RealFlagCoordinates F n b}
    {Ext : FlagChartExtension Cr} {hE : FlagChartRegular Ext}
    {C₀ : PacketCore (FlagLift F) F n b} {M : β → PacketCore (FlagLift F) F n b}
    {A : ControlledPacketTests F b R ι}
    {Ev : ∀ i, PacketEvaluation (jointFrameCore C₀ M) (A.test i)}
    (h : NumericalChartFrameColumnCertificate A (fun i => evalOfJoint (Ev i))
      (fun _ Ev' => ChartFrameBackgroundEvaluation Ext hE Ev')) :
    NumericalChartFrameColumnCertificate A Ev
      (fun _ Ev' => ChartFrameBackgroundEvaluation Ext hE Ev') := by
  rcases h with ⟨Ev', hlift, hgood, D, hcross, hcut, hsafe⟩ | ⟨σ, hfin, S, hδ⟩
  · refine Or.inl ⟨fun i => evalToJoint (Ev' i), hlift, hgood,
      diffBoundsToJoint D, numericalCrossControlToJoint hcross,
      fun src => (sourceIndexOfJoint_joinIndex src).symm.trans (hcut (sourceIndexOfJoint src)),
      fun i u hu hr => ?_⟩
    exact safeColumnToJoint (hsafe i u hu hr)
  · refine Or.inr ⟨σ, hfin, S, fun δ hδ0 hδ1 => ?_⟩
    obtain ⟨Ev', hlift, hgood, D, hcross, hcut, hsafe⟩ := hδ δ hδ0 hδ1
    exact ⟨fun i => evalToJoint (Ev' i), hlift, hgood,
      diffBoundsToJoint D, numericalCrossControlToJoint hcross,
      fun src => (sourceIndexOfJoint_joinIndex src).symm.trans (hcut (sourceIndexOfJoint src)),
      fun i u hu hr hS => safeColumnToJoint (hsafe i u hu hr hS)⟩


theorem columnCertificateToJoint {Cr : RealFlagCoordinates F n b}
    {Ext : FlagChartExtension Cr} {hE : FlagChartRegular Ext}
    {C₀ : PacketCore (FlagLift F) F n b} {M : β → PacketCore (FlagLift F) F n b}
    {A : ControlledPacketTests F b R ι}
    {Ev : ∀ i, PacketEvaluation (jointFrameCore C₀ M) (A.test i)}
    (h : ChartFrameColumnCertificate A (fun i => evalOfJoint (Ev i))
      (fun _ Ev' => ChartFrameBackgroundEvaluation Ext hE Ev')) :
    ChartFrameColumnCertificate A Ev
      (fun _ Ev' => ChartFrameBackgroundEvaluation Ext hE Ev') := by
  rcases h with ⟨Ev', hlift, hgood, D, hcross, hcut, hsafe⟩ | ⟨σ, hfin, S, hδ⟩
  · refine Or.inl ⟨fun i => evalToJoint (Ev' i), hlift, hgood,
      diffBoundsToJoint D, crossControlToJoint hcross,
      fun src => (sourceIndexOfJoint_joinIndex src).symm.trans (hcut (sourceIndexOfJoint src)),
      fun i u hu hr => ?_⟩
    exact safeColumnToJoint (hsafe i u hu hr)
  · refine Or.inr ⟨σ, hfin, S, fun δ hδ0 hδ1 => ?_⟩
    obtain ⟨Ev', hlift, hgood, D, hcross, hcut, hsafe⟩ := hδ δ hδ0 hδ1
    exact ⟨fun i => evalToJoint (Ev' i), hlift, hgood,
      diffBoundsToJoint D, crossControlToJoint hcross,
      fun src => (sourceIndexOfJoint_joinIndex src).symm.trans (hcut (sourceIndexOfJoint src)),
      fun i u hu hr hS => safeColumnToJoint (hsafe i u hu hr hS)⟩

end JointCoreTransport

/-! ### 3. High-level transfers for `roomPlan` on `jointFrameCore` -/

/-- Request the larger jet order before retaining the original finite plan.
See 03-separation.tex:91–112 and 04-calculus.tex:34–39,46–57,73–77. -/
def raisePlan {C₀ : PacketCore Tag F n b} (p : ℕ)
    (plan₀ : ∀ R : PacketRequest m n k b, PlannedPacketRequest C₀ R)
    (R : PacketRequest m n k b) : PlannedPacketRequest C₀ R :=
  { plan₀ (raiseRequestJetOrder R p) with
    refines := packetRequest_refines_trans (raiseRequestJetOrder_refines R p)
      (plan₀ (raiseRequestJetOrder R p)).refines }

theorem raiseCoherence {C₀ : PacketCore Tag F n b} {order : ℕ} (p : ℕ)
    {plan₀ : ∀ R : PacketRequest m n k b, PlannedPacketRequest C₀ R}
    (coh₀ : PacketCoherence C₀ order plan₀) :
    PacketCoherence C₀ order (raisePlan p plan₀) where
  identifies := fun R R' => coh₀.identifies (raiseRequestJetOrder R p) (raiseRequestJetOrder R' p)
  identifies_flag := fun R R' =>
    coh₀.identifies_flag (raiseRequestJetOrder R p) (raiseRequestJetOrder R' p)

theorem raiseRequestJetOrder_growthExtension {L R : PacketRequest m n k b}
    (h : L.GrowthExtension R) (p : ℕ) :
    (raiseRequestJetOrder L p).GrowthExtension (raiseRequestJetOrder R p) where
  refines := ⟨h.refines.1, h.refines.2.1, h.refines.2.2.1, h.refines.2.2.2.1,
    h.refines.2.2.2.2.1, h.refines.2.2.2.2.2.1, h.refines.2.2.2.2.2.2.1,
    h.refines.2.2.2.2.2.2.2.1, max_le_max h.refines.2.2.2.2.2.2.2.2.1 le_rfl,
    h.refines.2.2.2.2.2.2.2.2.2.1, h.refines.2.2.2.2.2.2.2.2.2.2.1,
    h.refines.2.2.2.2.2.2.2.2.2.2.2.1, h.refines.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.refines.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  retainedJoins := h.retainedJoins
  derivatives := h.derivatives
  maximumJoinEpsilon := h.maximumJoinEpsilon
  normalizations := h.normalizations
  jetOrder := by dsimp [raiseRequestJetOrder]; rw [h.jetOrder]
  taylorOrder := h.taylorOrder
  backstep := h.backstep
  angularBufferPowers := h.angularBufferPowers
  safeIntervalLength := h.safeIntervalLength
  collarWindowConstant := h.collarWindowConstant

theorem labelGrowthOfRaise {C : PacketCore Tag F n b} {R L : PacketRequest m n k b}
    {p : ℕ} {K : ℝ} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    (h : PacketLabelGrowth A E (raiseRequestJetOrder L p) K) :
    PacketLabelGrowth A E L K :=
  let ⟨H, hH, G⟩ := h
  ⟨H, hH, ⟨G.1, G.2, G.3, G.4⟩⟩

theorem jointCoherence {β : Type} [Fintype β] {C₀ : PacketCore Tag F n b}
    {M : β → PacketCore Tag F n b} {order : ℕ}
    {plan₀ : ∀ R : PacketRequest m n k b, PlannedPacketRequest C₀ R}
    {O : PacketRequest m n k b → OrdinaryRoom n b} {w : PacketRequest m n k b → ℝ}
    (hs : ∀ R, (O R).smaller ⊆ (plan₀ R).working.ordinary.smaller)
    (hl : ∀ R, (O R).larger ⊆ (plan₀ R).working.ordinary.larger)
    (coh₀ : PacketCoherence C₀ order plan₀) :
    PacketCoherence (jointFrameCore C₀ M) order
      (fun R => roomPlan C₀ M R (plan₀ R) (O R) (hs R) (hl R) (w R)) where
  identifies := fun R R' ι ι' A A' E E' hcov hcov' => by
    obtain ⟨H, H', hH, hH', hid⟩ := coh₀.identifies R R' ι ι'
      (reroomFamilyDown A (hl R)) (reroomFamilyDown A' (hl R'))
      (fun i => evalOfJoint (reroomEvalDown (hl R) (E i)))
      (fun i' => evalOfJoint (reroomEvalDown (hl R') (E' i'))) hcov hcov'
    refine ⟨H, H', hH, hH', fun i i' z a hj hj' hdom hdom' hjet hlift hza hza' hr hr' r r' => ?_⟩
    rcases a with ⟨s, l⟩ | ⟨nd, s, l⟩ | ⟨s, bnd, nd⟩ | ⟨s, bnd, nd⟩ | ⟨c⟩
    · exact hid i i' z (.raw s l) hj hj' hdom hdom' hjet hlift hza hza' hr hr' r r'
    · exact hid i i' z (.backgroundRaw nd s l) hj hj' hdom hdom' hjet hlift hza hza' hr hr' r r'
    · exact hid i i' z (.background s bnd nd) hj hj' hdom hdom' hjet hlift hza hza' hr hr' r r'
    · exact hid i i' z (.logarithm s bnd nd) hj hj' hdom hdom' hjet hlift hza hza' hr hr' r r'
    · exact hid i i' z (.cutoff c) hj hj' hdom hdom' hjet hlift hza hza' hr hr' r r'
  identifies_flag := fun R R' ι ι' A A' E E' hcov hcov' => by
    obtain ⟨H, H', hH, hH', hid⟩ := coh₀.identifies_flag R R' ι ι'
      (reroomFamilyDown A (hl R)) (reroomFamilyDown A' (hl R'))
      (fun i => flagAtomEvalOfJoint (reroomFlagAtomEvalDown (hl R) (E i)))
      (fun i' => flagAtomEvalOfJoint (reroomFlagAtomEvalDown (hl R') (E' i'))) hcov hcov'
    refine ⟨H, H', hH, hH', fun i i' z a hj hj' hdom hdom' hjet hlift hza hza' hr hr' r r' => ?_⟩
    rcases a with ⟨nd, s, l⟩ | ⟨s, bnd, nd⟩ | ⟨s, bnd, nd⟩ | ⟨c⟩
    · exact hid i i' z (.backgroundRaw nd s l) hj hj' hdom hdom' hjet hlift hza hza' hr hr' r r'
    · exact hid i i' z (.background s bnd nd) hj hj' hdom hdom' hjet hlift hza hza' hr hr' r r'
    · exact hid i i' z (.logarithm s bnd nd) hj hj' hdom hdom' hjet hlift hza hza' hr hr' r r'
    · exact hid i i' z (.cutoff c) hj hj' hdom hdom' hjet hlift hza hza' hr hr' r r'

theorem jointPlannedResponse {β : Type} [Fintype β] {C₀ : PacketCore Tag F n b}
    {M : β → PacketCore Tag F n b}
    (p : ℕ) (D₀ : PacketData C₀)
    {O : PacketRequest m n k b → OrdinaryRoom n b} {w : PacketRequest m n k b → ℝ}
    (hs : ∀ R, (O R).smaller ⊆ (raisePlan p D₀.plan R).working.ordinary.smaller)
    (hl : ∀ R, (O R).larger ⊆ (raisePlan p D₀.plan R).working.ordinary.larger)
    {growthBound : PacketRequest m n k b → ℝ}
    (hgb : ∀ L, D₀.uniform_forward_anchors.growthBound L ≤ growthBound L)
    (hkeeps : ∀ R ι A hA hr E, (D₀.planned_response R ι A hA hr E).KeepsJoins) :
    PlannedResponsesOn (jointFrameCore C₀ M)
      (fun R => roomPlan C₀ M R (raisePlan p D₀.plan R) (O R) (hs R) (hl R) (w R))
      (fun R ι A =>
        D₀.familyRooms (raiseRequestJetOrder R p) ι (reroomFamilyDown A (hl R))) growthBound := by
  intro R ι A hcov hrooms seed
  let R_up := raiseRequestJetOrder R p
  let A₀ := reroomFamilyDown A (hl R)
  let seed₀ := fun i => flagEvalOfJoint (reroomFlagEvalDown (hl R) (seed i))
  let resp₀ := D₀.planned_response R_up ι A₀ hcov hrooms seed₀
  have hdom : ∀ i sign j z, z ∈ ((resp₀.family.test i).geometry.room sign j).domain →
      z ∈ (resp₀.family.test i).ordinary.domain ∧
        (resp₀.family.test i).ordinary.value z ∈ (O R).larger := by
    intro i sign j z hz
    have hzA := (A.test i).room_ordinary_range (resp₀.domain_subset i sign j hz)
    refine ⟨((resp₀.family.test i).room_ordinary_range hz).1, ?_⟩
    have hval : (resp₀.family.test i).ordinary.value = (A.test i).ordinary.value :=
      (resp₀.same_inputs i).2.2.2.2.2.symm
    rw [hval]
    exact hzA.2
  have hsw : ∀ i, max (D₀.plan R_up).working.minimumSideWeight (w R) ≤
      (resp₀.family.test i).geometry.sideWeight := by
    intro i
    rw [resp₀.side_weight i]
    exact (A.test i).side_weight_guard
  refine ⟨{
    family := reroomFamilyUp resp₀.family hdom hsw
    evaluation := fun i => evalToJoint (reroomEvalUp (hdom i) (hsw i) (resp₀.evaluation i))
    bounds := diffBoundsToJoint (reroomDiffBoundsUp hdom hsw resp₀.bounds)
    same_inputs := resp₀.same_inputs
    domain_subset := resp₀.domain_subset
    side_weight := resp₀.side_weight
    side_power := resp₀.side_power
    epsilon := resp₀.epsilon
    contours := resp₀.contours
    side_defining := resp₀.side_defining
    cutoff_overlap := resp₀.cutoff_overlap
    seed_coverage := resp₀.seed_coverage
    threshold := resp₀.threshold
    threshold_expressions := resp₀.threshold_expressions
    retained_threshold_expressions := resp₀.retained_threshold_expressions
    family_threshold_expressions := resp₀.family_threshold_expressions
    family_ready := resp₀.family_ready
    family_logarithm := resp₀.family_logarithm
    full_forward_ray := resp₀.full_forward_ray
    lifts := resp₀.lifts },
    D₀.planned_transition R_up ι A₀ hcov hrooms seed₀,
    D₀.planned_background R_up ι A₀ hcov hrooms seed₀,
    fun L hL => by
      have hpg := D₀.planned_growth R_up ι A₀ hcov hrooms seed₀ (raiseRequestJetOrder L p)
        (raiseRequestJetOrder_growthExtension hL p)
      rw [D₀.uniform_forward_anchors.growthBound_sameShape (raiseRequestJetOrder L p) L
        ⟨rfl, rfl, rfl, rfl⟩] at hpg
      exact labelGrowth_mono (hgb L)
        (labelGrowthToJoint (reroomLabelGrowthUp hdom hsw (labelGrowthOfRaise hpg))),
    hkeeps R_up ι A₀ hcov hrooms seed₀⟩

theorem jointColumnStructure {Cr : RealFlagCoordinates F n b}
    {E : FlagChartExtension Cr} {hE : FlagChartRegular E}
    {β : Type} [Fintype β] {C₀ : PacketCore (FlagLift F) F n b}
    {M : β → PacketCore (FlagLift F) F n b}
    {plan₀ : ∀ R : PacketRequest m n k b, PlannedPacketRequest C₀ R}
    {O : PacketRequest m n k b → OrdinaryRoom n b} {w : PacketRequest m n k b → ℝ}
    (hs : ∀ R, (O R).smaller ⊆ (plan₀ R).working.ordinary.smaller)
    (hl : ∀ R, (O R).larger ⊆ (plan₀ R).working.ordinary.larger)
    (hcol₀ : ChartFrameColumnStructure E hE C₀ plan₀) :
    ChartFrameColumnStructure E hE (jointFrameCore C₀ M)
      (fun R => roomPlan C₀ M R (plan₀ R) (O R) (hs R) (hl R) (w R)) :=
  fun R Req hReq ι T hcov hrooms Ev hbg =>
    columnCertificateToJoint (hcol₀ R Req
      (packetRequest_refines_trans (refines_reroom (plan₀ R).working (hs R) (hl R) (w R)) hReq)
      ι T hcov hrooms (fun i => evalOfJoint (Ev i)) hbg)

theorem numericalJointColumnStructure {Cr : RealFlagCoordinates F n b}
    {E : FlagChartExtension Cr} {hE : FlagChartRegular E}
    {β : Type} [Fintype β] {C₀ : PacketCore (FlagLift F) F n b}
    {M : β → PacketCore (FlagLift F) F n b}
    {plan₀ : ∀ R : PacketRequest m n k b, PlannedPacketRequest C₀ R}
    {O : PacketRequest m n k b → OrdinaryRoom n b} {w : PacketRequest m n k b → ℝ}
    (hs : ∀ R, (O R).smaller ⊆ (plan₀ R).working.ordinary.smaller)
    (hl : ∀ R, (O R).larger ⊆ (plan₀ R).working.ordinary.larger)
    (hcol₀ : NumericalChartFrameColumnStructure E hE C₀ plan₀) :
    NumericalChartFrameColumnStructure E hE (jointFrameCore C₀ M)
      (fun R => roomPlan C₀ M R (plan₀ R) (O R) (hs R) (hl R) (w R)) :=
  fun R Req hReq ι T hcov hrooms Ev hbg =>
    numericalColumnCertificateToJoint (hcol₀ R Req
      (packetRequest_refines_trans (refines_reroom (plan₀ R).working (hs R) (hl R) (w R)) hReq)
      ι T hcov hrooms (fun i => evalOfJoint (Ev i)) hbg)


theorem jointChartBounds {Cr : RealFlagCoordinates F n b}
    {E : FlagChartExtension Cr} {hE : FlagChartRegular E}
    {β : Type} [Fintype β] {C₀ : PacketCore (FlagLift F) F n b}
    {M : β → PacketCore (FlagLift F) F n b}
    {plan₀ : ∀ R : PacketRequest m n k b, PlannedPacketRequest C₀ R}
    {O : PacketRequest m n k b → OrdinaryRoom n b} {w : PacketRequest m n k b → ℝ}
    (hs : ∀ R, (O R).smaller ⊆ (plan₀ R).working.ordinary.smaller)
    (hl : ∀ R, (O R).larger ⊆ (plan₀ R).working.ordinary.larger)
    (hbds₀ : ChartFrameFamilyBounds E hE C₀ plan₀) :
    ChartFrameFamilyBounds E hE (jointFrameCore C₀ M)
      (fun R => roomPlan C₀ M R (plan₀ R) (O R) (hs R) (hl R) (w R)) := by
  intro R ι T hcov hrooms Ev hbg
  obtain ⟨Ev', ⟨D⟩, hlift, hbg'⟩ := hbds₀ R ι (reroomFamilyDown T (hl R)) hcov hrooms
    (fun i => evalOfJoint (reroomEvalDown (hl R) (Ev i))) hbg
  exact ⟨fun i => evalToJoint (reroomEvalFromDown (hl R) (Ev' i)),
    ⟨diffBoundsToJoint (reroomDiffBoundsFromDown (hl R) D)⟩, hlift, hbg'⟩

theorem jointGrowth {Cr : RealFlagCoordinates F n b}
    {E : FlagChartExtension Cr} {hE : FlagChartRegular E}
    {β : Type} [Fintype β] {C₀ : PacketCore (FlagLift F) F n b}
    {M : β → PacketCore (FlagLift F) F n b} {q₀ q : ℕ} {w : ℝ}
    {B : Set (ComplexSpace n)} {growthBound₀ growthBound : PacketRequest m n k b → ℝ}
    (hq₀ : q₀ ≤ q)
    (hgb : ∀ L, growthBound₀ L ≤ growthBound L)
    (hgr₀ : ChartFrameLabelGrowth E hE C₀ B q₀ w growthBound₀) :
    ChartFrameLabelGrowth E hE (jointFrameCore C₀ M) B q w growthBound :=
  fun R ι Tf Ev L hq hw hbox hrooms hbg hL covered =>
    labelGrowth_mono (hgb L)
      (labelGrowthToJoint
        (hgr₀ R ι Tf (fun i => evalOfJoint (Ev i)) L (hq₀.trans hq) hw hbox hrooms hbg hL covered))

theorem jointCoverage {Cr : RealFlagCoordinates F n b}
    {E : FlagChartExtension Cr}
    {β : Type} [Fintype β] {C₀ : PacketCore (FlagLift F) F n b}
    {M : β → PacketCore (FlagLift F) F n b}
    {plan₀ : ∀ R : PacketRequest m n k b, PlannedPacketRequest C₀ R}
    {O : PacketRequest m n k b → OrdinaryRoom n b} {w : PacketRequest m n k b → ℝ}
    (hs : ∀ R, (O R).smaller ⊆ (plan₀ R).working.ordinary.smaller)
    (hl : ∀ R, (O R).larger ⊆ (plan₀ R).working.ordinary.larger)
    (hcov₀ : ∀ (R : PacketRequest m n k b) (M : ℝ) (p : ℕ) (ε : VanishingModulus),
      ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
        ∀ T : PacketTest F n b (plan₀ R).working, ChartTestRooms E T →
          T.geometry.constant ≤ M → T.geometry.bufferPower ≤ p → T.geometry.polylogPower ≤ p →
          (∀ u, T.geometry.error.value u ≤ ε.value u) →
          ChartRawCovered C₀.toPacketAtlas T H) :
    ∀ (R : PacketRequest m n k b) (M_const : ℝ) (p : ℕ) (ε : VanishingModulus),
      ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
        ∀ T : PacketTest F n b
          (roomPlan C₀ M R (plan₀ R) (O R) (hs R) (hl R) (w R)).working,
          ChartTestRooms E T →
          T.geometry.constant ≤ M_const → T.geometry.bufferPower ≤ p →
          T.geometry.polylogPower ≤ p →
          (∀ u, T.geometry.error.value u ≤ ε.value u) →
          ChartRawCovered (jointFrameCore C₀ M).toPacketAtlas T H := by
  intro R M_const p ε
  obtain ⟨H, hcomp, hcov⟩ := hcov₀ R M_const p ε
  exact ⟨H, hcomp, fun T hrooms hM hbuf hpoly herr =>
    hcov (reroomTestDown T (hl R)) hrooms hM hbuf hpoly herr⟩

/-- The selected common room keeps the transitions of the retained joins.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
theorem jointPlanLater {β : Type} [Fintype β] {C₀ : PacketCore Tag F n b}
    {M : β → PacketCore Tag F n b}
    {plan₀ : ∀ R : PacketRequest m n k b, PlannedPacketRequest C₀ R}
    {O : PacketRequest m n k b → OrdinaryRoom n b} {w : PacketRequest m n k b → ℝ}
    (hs : ∀ R, (O R).smaller ⊆ (plan₀ R).working.ordinary.smaller)
    (hl : ∀ R, (O R).larger ⊆ (plan₀ R).working.ordinary.larger)
    (transitions : ∀ R, PacketRequest.KeepsJoinedTransitions R (plan₀ R).working)
    (hjoin₀ : ∀ R,
      (plan₀ R).working.retainedJoins = R.retainedJoins ∧
      (∀ j ∈ R.retainedJoins,
        (plan₀ R).working.maximumJoinEpsilon j = R.maximumJoinEpsilon j) ∧
      ∀ r ∈ (plan₀ R).working.normalizations, r ∉ R.normalizations →
        ∀ j ∈ R.retainedJoins, ∀ l, l ≤ j → r.exponent l = 0) :
    ∀ Req R, LaterRequestExtension Req R →
      LaterRequestExtension Req
        (roomPlan C₀ M R (plan₀ R) (O R) (hs R) (hl R) (w R)).working := by
  intro Req R ⟨href, heps, hbuf, hsafe, hcol, hnorm, kept⟩
  refine ⟨packetRequest_refines_trans href
      (roomPlan C₀ M R (plan₀ R) (O R) (hs R) (hl R) (w R)).refines,
    fun j hj => ?_,
    fun p hp => (plan₀ R).buffer_requests p (hbuf p hp),
    (plan₀ R).safe_interval.trans hsafe,
    hcol.trans (plan₀ R).collar_window,
    fun r hr hno j hj l hlj => ?_, fun t ht hj => kept t (transitions R t ht (href.2.1 hj)) hj⟩
  · change Req.maximumJoinEpsilon j ≤ (plan₀ R).working.maximumJoinEpsilon j
    rw [(hjoin₀ R).2.1 j (href.2.1 hj)]
    exact heps j hj
  · by_cases hrR : r ∈ R.normalizations
    · exact hnorm r hrR hno j hj l hlj
    · exact (hjoin₀ R).2.2 r hr hrR j (href.2.1 hj) l hlj

theorem jointChartEvaluation {Cr : RealFlagCoordinates F n b}
    {a₀ : ℕ} {K₀ : ScalarKernel a₀} {model₀ : PrimitiveCertificate K₀}
    {A₀ : PrimitiveFlagMap model₀ Cr} {word₀ : List (Fin a₀)}
    {E : FlagChartExtension Cr} {V : Set (Space k)}
    (Q₀ : ChartFramePacket A₀ word₀ E V)
    {β : Type} [Fintype β] {M : β → PacketCore (FlagLift F) F n b}
    {W : PacketRequest m n k b} (hW : W.ordinary.larger ⊆ E.domain)
    (t : PacketTest F n b W) {U : Set ℂ} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ t.ordinary.value U)
    (hsmall : ∀ z ∈ t.path.domain, t.path.freeLog z (pathSmallestFree t.path) = Complex.exp z)
    (hdet : ∀ sign j, t.geometry.determination sign j =
      chartDetermination E t.path t.ordinary.value U hU hf)
    (hlog : ∀ sign j z, z ∈ (t.geometry.room sign j).domain → ChartLogRegion t.path j z)
    (H : RateThreshold m) (hcov : ChartRawCovered (jointFrameCore Q₀.core M).toPacketAtlas t H)
    (hready : ∀ sign j z, z ∈ (t.geometry.room sign j).domain → H.Ready t.path z.re) :
    ∃ Ev : PacketEvaluation (jointFrameCore Q₀.core M) t,
      Ev.lift = (fun _ j => flagBandLift t.path j) ∧
        ChartFrameBackgroundEvaluation E Q₀.regular Ev := by
  have hroom : ∀ sign j, (t.geometry.room sign j).domain ⊆ chartFramePreimage t E.domain :=
    fun sign j z hz =>
      ⟨(t.room_ordinary_range hz).1, hW (t.room_ordinary_range hz).2⟩
  obtain ⟨Ev₀, hlift, hbg⟩ :=
    Q₀.exists_chartFrameEvaluation t hroom hU hf hsmall hdet hlog H hcov hready
  exact ⟨evalToJoint Ev₀, hlift, hbg⟩

def listMax {β : Type} (x₀ : ℝ) (f : β → ℝ) : List β → ℝ
  | [] => x₀
  | c :: l => max (f c) (listMax x₀ f l)

theorem le_listMax_base {β : Type} (x₀ : ℝ) (f : β → ℝ) :
    ∀ l : List β, x₀ ≤ listMax x₀ f l
  | [] => le_rfl
  | _ :: l => (le_listMax_base x₀ f l).trans (le_max_right _ _)

theorem le_listMax_of_mem {β : Type} (x₀ : ℝ) (f : β → ℝ) {c : β} :
    ∀ {l : List β}, c ∈ l → f c ≤ listMax x₀ f l
  | _ :: _, List.Mem.head _ => le_max_left _ _
  | _ :: _, List.Mem.tail _ h => (le_listMax_of_mem x₀ f h).trans (le_max_right _ _)

def listMaxNat {β : Type} (x₀ : ℕ) (f : β → ℕ) : List β → ℕ
  | [] => x₀
  | c :: l => max (f c) (listMaxNat x₀ f l)

theorem le_listMaxNat_base {β : Type} (x₀ : ℕ) (f : β → ℕ) :
    ∀ l : List β, x₀ ≤ listMaxNat x₀ f l
  | [] => le_rfl
  | _ :: l => (le_listMaxNat_base x₀ f l).trans (le_max_right _ _)

theorem le_listMaxNat_of_mem {β : Type} (x₀ : ℕ) (f : β → ℕ) {c : β} :
    ∀ {l : List β}, c ∈ l → f c ≤ listMaxNat x₀ f l
  | _ :: _, List.Mem.head _ => le_max_left _ _
  | _ :: _, List.Mem.tail _ h => (le_listMaxNat_of_mem x₀ f h).trans (le_max_right _ _)

theorem chartRawCovered_mono {P : PacketAtlas (FlagLift F) F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {H₁ H₂ : RateThreshold m}
    (hsub : ∀ e ∈ H₁.comparisons, e ∈ H₂.comparisons)
    (hcov : ChartRawCovered P T H₁) : ChartRawCovered P T H₂ :=
  fun sign α z hw hd => hcov sign α z ⟨hw.1, fun e he => hw.2 e (hsub e he)⟩ hd

end Hilbert16.RawPackets
