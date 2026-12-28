import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.DerivAtlasDef
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.Pending.DerivAtlas
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandAnalytic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.TailWindow
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Evaluations of derivative tails

Source: 04-calculus.tex:93–109,245–268,356–402.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

open Classical

private lemma jet_const {d : ℕ} (c : ℂ) :
    ∀ word : List (ComplexDerivativeSlot d),
      complexIndependentJet word (fun _ : ComplexSpace d => c) =
        fun _ => if word = [] then c else 0 := by
  intro word
  induction word with
  | nil =>
      funext _
      unfold complexIndependentJet
      rfl
  | cons head tail ih =>
      funext x
      cases head with
      | mk j imag =>
          rw [show complexIndependentJet ((j, imag) :: tail) (fun _ : ComplexSpace d => c) x =
              fderiv ℝ (complexIndependentJet tail (fun _ : ComplexSpace d => c)) x
                (Pi.single j (if imag then Complex.I else 1)) from rfl]
          rw [ih]
          simp [List.cons_ne_nil]

/-- Jets of a constant lifted function, zero off the chosen domain. -/
private def constantOn {d : ℕ} (c : ℂ) (t : Tag) (D : Set ℂ)
    (input : ℂ → ComplexSpace d) :
    LiftedEvaluation (liftedConstant Tag d c) D input where
  lift := t
  jet := fun word z => if z ∈ D then (if word = [] then c else 0) else 0
  locally_represented := by
    intro z hz
    refine ⟨Set.univ, t, isOpen_univ, Set.mem_univ z, rfl, ?_⟩
    intro w hw
    refine ⟨Set.mem_univ _, ?_⟩
    intro word
    rw [ite_eq_left hw.2]
    have hv : (liftedConstant Tag d c).value t = fun _ => c := rfl
    rw [hv]
    exact (congrFun (jet_const c word) (input w)).symm

private lemma constantOn_lift {d : ℕ} (c : ℂ) (t : Tag) (D : Set ℂ)
    (input : ℂ → ComplexSpace d) :
    (constantOn c t D input).lift = t := rfl

/-- Moving a lifted evaluation along an equality of domains. -/
private def castDomainEvaluation {d : ℕ} {g : LiftedFunction Tag d} {D D' : Set ℂ}
    {input : ℂ → ComplexSpace d} (h : D = D') (E : LiftedEvaluation g D input) :
    LiftedEvaluation g D' input :=
  h ▸ E

private lemma castDomainEvaluation_lift {d : ℕ} {g : LiftedFunction Tag d} {D D' : Set ℂ}
    {input : ℂ → ComplexSpace d} (h : D = D') (E : LiftedEvaluation g D input) :
    (castDomainEvaluation h E).lift = E.lift := by
  cases h
  rfl

private lemma castDomainEvaluation_jet {d : ℕ} {g : LiftedFunction Tag d} {D D' : Set ℂ}
    {input : ℂ → ComplexSpace d} (h : D = D') (E : LiftedEvaluation g D input) :
    (castDomainEvaluation h E).jet = E.jet := by
  cases h
  rfl

/-- Moving a lifted evaluation along an equality of lifted functions. -/
private def castFunctionEvaluation {d : ℕ} {g g' : LiftedFunction Tag d} {D : Set ℂ}
    {input : ℂ → ComplexSpace d} (h : g = g') (E : LiftedEvaluation g D input) :
    LiftedEvaluation g' D input :=
  h ▸ E

private lemma castFunctionEvaluation_lift {d : ℕ} {g g' : LiftedFunction Tag d} {D : Set ℂ}
    {input : ℂ → ComplexSpace d} (h : g = g') (E : LiftedEvaluation g D input) :
    (castFunctionEvaluation h E).lift = E.lift := by
  cases h
  rfl

private lemma castFunctionEvaluation_jet {d : ℕ} {g g' : LiftedFunction Tag d} {D : Set ℂ}
    {input : ℂ → ComplexSpace d} (h : g = g') (E : LiftedEvaluation g D input) :
    (castFunctionEvaluation h E).jet = E.jet := by
  cases h
  rfl

/-- Restriction that sends every jet outside the smaller domain to zero. -/
private def restrictTo {d : ℕ} {g : LiftedFunction Tag d} {D D' : Set ℂ}
    {input : ℂ → ComplexSpace d} (E : LiftedEvaluation g D input) (hsub : D' ⊆ D) :
    LiftedEvaluation g D' input where
  lift := E.lift
  jet := fun word z => if z ∈ D' then E.jet word z else 0
  locally_represented := by
    intro z hz
    obtain ⟨W, r, hW, hzW, htag, hloc⟩ := E.locally_represented z (hsub hz)
    refine ⟨W, r, hW, hzW, htag, ?_⟩
    intro w hw
    have hloc' := hloc w ⟨hw.1, hsub hw.2⟩
    refine ⟨hloc'.1, ?_⟩
    intro word
    rw [ite_eq_left hw.2]
    exact hloc'.2 word

private lemma restrictTo_lift {d : ℕ} {g : LiftedFunction Tag d} {D D' : Set ℂ}
    {input : ℂ → ComplexSpace d} (E : LiftedEvaluation g D input) (hsub : D' ⊆ D) :
    (restrictTo E hsub).lift = E.lift := rfl

/-- The same jets on `D`, and zero outside `D`. -/
private def zeroOff {d : ℕ} {g : LiftedFunction Tag d} {D : Set ℂ}
    {input : ℂ → ComplexSpace d} (E : LiftedEvaluation g D input) :
    LiftedEvaluation g D input where
  lift := E.lift
  jet := fun word z => if z ∈ D then E.jet word z else 0
  locally_represented := by
    intro z hz
    obtain ⟨W, r, hW, hzW, htag, hloc⟩ := E.locally_represented z hz
    refine ⟨W, r, hW, hzW, htag, ?_⟩
    intro w hw
    have hloc' := hloc w hw
    refine ⟨hloc'.1, ?_⟩
    intro word
    rw [ite_eq_left hw.2]
    exact hloc'.2 word

private lemma zeroOff_lift {d : ℕ} {g : LiftedFunction Tag d} {D : Set ℂ}
    {input : ℂ → ComplexSpace d} (E : LiftedEvaluation g D input) :
    (zeroOff E).lift = E.lift := rfl

private lemma zeroOff_jet_out {d : ℕ} {g : LiftedFunction Tag d} {D : Set ℂ}
    {input : ℂ → ComplexSpace d} (E : LiftedEvaluation g D input)
    (word : List (ComplexDerivativeSlot d)) {z : ℂ} (hz : z ∉ D) :
    (zeroOff E).jet word z = 0 := by
  simp only [zeroOff]
  exact ite_eq_right hz

/-- Evaluation of a constant multiple, on the same domain and determination. -/
private noncomputable def constMulEval {d : ℕ} {g : LiftedFunction Tag d} (c : ℂ)
    {D : Set ℂ} {input : ℂ → ComplexSpace d} (E : LiftedEvaluation g D input) :
    LiftedEvaluation (liftedMul (liftedConstant Tag d c) g) D input := by
  classical
  refine evaluationOfLocalCoverage (liftedMul (liftedConstant Tag d c) g) D input E.lift ?_
  intro z hz
  obtain ⟨W, r, hW, hzW, htag, hloc⟩ := E.locally_represented z hz
  refine ⟨W, ⟨E.lift, E.lift, r, rfl, htag⟩, hW, hzW, rfl, ?_⟩
  intro w hw
  exact ⟨Set.mem_univ _, (hloc w hw).1⟩

private lemma constMulEval_lift {d : ℕ} {g : LiftedFunction Tag d} (c : ℂ)
    {D : Set ℂ} {input : ℂ → ComplexSpace d} (E : LiftedEvaluation g D input) :
    (constMulEval c E).lift = E.lift := by
  unfold constMulEval evaluationOfLocalCoverage
  rfl

/-- Evaluation of a sum on a domain contained in both summands. -/
private noncomputable def addEval {d : ℕ} {F G : LiftedFunction Tag d}
    {DF DG D : Set ℂ} {input : ℂ → ComplexSpace d}
    (EF : LiftedEvaluation F DF input) (EG : LiftedEvaluation G DG input)
    (hL : EF.lift = EG.lift) (hsub : D ⊆ DF ∩ DG) :
    LiftedEvaluation (liftedAdd F G) D input := by
  classical
  refine evaluationOfLocalCoverage (liftedAdd F G) D input EF.lift ?_
  intro z hz
  obtain ⟨hzF, hzG⟩ := hsub hz
  obtain ⟨WF, rF, hWF, hzWF, htagF, hF⟩ := EF.locally_represented z hzF
  obtain ⟨WG, rG, hWG, hzWG, htagG, hG⟩ := EG.locally_represented z hzG
  refine ⟨WF ∩ WG, ⟨EF.lift, rF, rG, htagF, htagG.trans hL.symm⟩,
    hWF.inter hWG, ⟨hzWF, hzWG⟩, rfl, ?_⟩
  intro w hw
  obtain ⟨⟨hwF, hwG⟩, hwD⟩ := hw
  obtain ⟨hwDF, hwDG⟩ := hsub hwD
  exact ⟨(hF w ⟨hwF, hwDF⟩).1, (hG w ⟨hwG, hwDG⟩).1⟩

private lemma addEval_lift {d : ℕ} {F G : LiftedFunction Tag d}
    {DF DG D : Set ℂ} {input : ℂ → ComplexSpace d}
    (EF : LiftedEvaluation F DF input) (EG : LiftedEvaluation G DG input)
    (hL : EF.lift = EG.lift) (hsub : D ⊆ DF ∩ DG) :
    (addEval EF EG hL hsub).lift = EF.lift := by
  unfold addEval evaluationOfLocalCoverage
  rfl

private lemma rawProductEvaluation_lift
    (A B : RawCoefficientFamily Tag m n k b) (sign : Bool)
    (d : Fin (m + 1)) (μ : Space d.val) (D : Set ℂ)
    (input : ℂ → ComplexSpace (n + k)) (t : Tag)
    (left : ∀ p : RawProductIndex A B sign d μ,
      LiftedEvaluation (A.raw sign ⟨d, p.val.1⟩) D input)
    (right : ∀ p : RawProductIndex A B sign d μ,
      LiftedEvaluation (B.raw sign ⟨d, p.val.2⟩) D input)
    (hleft : ∀ p, (left p).lift = t) (hright : ∀ p, (right p).lift = t) :
    (rawProductEvaluation A B sign d μ D input t left right hleft hright).lift = t := by
  unfold rawProductEvaluation evaluationOfLocalCoverage
  rfl

private lemma tailEvalOn_terminal_raw_lift {C : PacketCore Tag F n b}
    {S : PacketRequest m n k b} {V : PacketAtlas Tag F n b} {W : PacketRequest m n k b}
    {Tst : PacketTest F n b W} {E : PacketEvaluation C Tst}
    (L : TailEvalOn S V E) (sign : Bool) (β : PacketLabel m) (h : ¬ β.1.val < m) :
    (L.raw sign β).lift = E.terminalLift sign := by
  rcases β with ⟨j, ν⟩
  induction j using Fin.lastCases with
  | last =>
      exact L.terminal_lift sign ν
  | cast j' =>
      exact False.elim (h j'.isLt)

/-- The slot term of a derivative raw, evaluated on a domain inside the domain of a tail
evaluation: the slot jet of the raw on a reachable prefix, the zero function elsewhere. -/
private noncomputable def slotTermEval (V : PacketAtlas Tag F n b)
    (slot : ComplexDerivativeSlot (n + k)) (sign : Bool) (α : PacketLabel m)
    (t : Tag) {D D' : Set ℂ} {input : ℂ → ComplexSpace (n + k)}
    (E : LiftedEvaluation (V.raw sign α) D' input) (hE : E.lift = t) (hsub : D ⊆ D') :
    {E' : LiftedEvaluation (derivSlotTerm V slot sign α) D input // E'.lift = t} := by
  by_cases hr : Hilbert16.PacketCalculus.reachableRawPrefix V.tree sign
      (Nat.lt_succ_iff.mp α.1.isLt) α.2
  · have hfun : derivSlotTerm V slot sign α = liftedIndependentJet (V.raw sign α) [slot] := by
      unfold derivSlotTerm
      rw [ite_eq_left hr]
    refine ⟨castFunctionEvaluation hfun.symm (liftedJetEvaluation (restrictTo E hsub) [slot]), ?_⟩
    rw [castFunctionEvaluation_lift, liftedJetEvaluation_lift, restrictTo_lift]
    exact hE
  · have hfun : derivSlotTerm V slot sign α = liftedConstant Tag (n + k) 0 := by
      unfold derivSlotTerm
      rw [ite_eq_right hr]
    refine ⟨castFunctionEvaluation hfun.symm (constantOn 0 t D input), ?_⟩
    rw [castFunctionEvaluation_lift, constantOn_lift]

section

variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
  {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π g)
  (slot : ComplexDerivativeSlot (n + k))
  (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)

private lemma le_bands {q : Fin m} (hq : p ≤ q) : q ∈ bandsFrom p := by
  simp only [bandsFrom, Finset.mem_filter, Finset.mem_univ, true_and]
  exact hq

private lemma requestedTail_domainUses (q : Fin m) (R₀ : PacketRequest m n k b) :
    (requestedTailRequest q R₀).domainUses = R₀.domainUses := by
  unfold requestedTailRequest
  rfl

private lemma requestedTail_mem_labels (_q : Fin m) (R₀ : PacketRequest m n k b)
    {x : Bool × PacketLabel m} (hx : x ∈ R₀.labels) :
    x ∈ (requestedTailRequest _q R₀).labels := by
  unfold requestedTailRequest
  exact Finset.mem_union.mpr (Or.inl hx)

private lemma label_mem_derivTail (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b)
    (R₀ : PacketRequest m n k b) {x : Bool × PacketLabel m} (hx : x ∈ R₀.labels) :
    x ∈ (derivTailRequest V S p π slot R₀).labels := by
  unfold derivTailRequest
  exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)

private lemma label_mem_derivOutput (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b)
    (R₀ : PacketRequest m n k b) {x : Bool × PacketLabel m} (hx : x ∈ R₀.labels) :
    x ∈ (tailRequested p π (derivTailRequest V S p π slot R₀)).labels := by
  unfold tailRequested
  exact Finset.mem_union.mpr (Or.inl (label_mem_derivTail slot V S R₀ hx))

private lemma tailFiber_mem (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b)
    (R₀ : PacketRequest m n k b) {sign : Bool} {α : PacketLabel m} {q : Fin m}
    {pr : Space α.1.val × Space α.1.val}
    (hα : (sign, α) ∈ R₀.labels) (hq : p ≤ q) (hlt : q.val < α.1.val)
    (hpr : pr ∈ mixedFiber V S p π q sign α.1 α.2)
    (hU : UnderPrefix p π ⟨α.1, pr.1⟩) :
    (sign, (⟨α.1, pr.1⟩ : PacketLabel m)) ∈
      (tailRequested p π (derivTailRequest V S p π slot R₀)).labels := by
  have hlist : (sign, (⟨α.1, pr.1⟩ : PacketLabel m)) ∈
      derivTailFiberLabels V S p π (sign, α) := by
    unfold derivTailFiberLabels
    refine List.mem_flatMap.mpr ⟨q, ?_, ?_⟩
    · exact List.mem_filter.mpr ⟨Finset.mem_toList.mpr (le_bands hq), decide_eq_true hlt⟩
    · refine List.mem_map.mpr ⟨pr, ?_, rfl⟩
      exact List.mem_filter.mpr ⟨Finset.mem_toList.mpr hpr, decide_eq_true hU⟩
  have hfin : (sign, (⟨α.1, pr.1⟩ : PacketLabel m)) ∈
      (R₀.labels.toList.flatMap (derivTailFiberLabels V S p π)).toFinset :=
    List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨(sign, α), Finset.mem_toList.mpr hα, hlist⟩)
  have hderiv : (sign, (⟨α.1, pr.1⟩ : PacketLabel m)) ∈
      (derivTailRequest V S p π slot R₀).labels := by
    unfold derivTailRequest
    exact Finset.mem_union_left _ (Finset.mem_union_right _ hfin)
  unfold tailRequested
  exact Finset.mem_union.mpr (Or.inl hderiv)

private lemma symbolFiber_mem (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b)
    (R₀ : PacketRequest m n k b) {sign : Bool} {α : PacketLabel m} {q : Fin m}
    {pr : Space α.1.val × Space α.1.val}
    (hα : (sign, α) ∈ R₀.labels) (_hq : p ≤ q) (hlt : q.val < α.1.val)
    (hpr : pr ∈ mixedFiber V S p π q sign α.1 α.2)
    (hR : UnderPrefix q 0 ⟨α.1, pr.2⟩) :
    (sign, (⟨α.1, pr.2⟩ : PacketLabel m)) ∈
      (requestedTailRequest q (derivSymbolRequest V S p π q R₀)).labels := by
  have hlist : (sign, (⟨α.1, pr.2⟩ : PacketLabel m)) ∈
      derivSymbolFiberLabels V S p π q (sign, α) := by
    unfold derivSymbolFiberLabels
    rw [ite_eq_left hlt]
    refine List.mem_map.mpr ⟨pr, ?_, rfl⟩
    exact List.mem_filter.mpr ⟨Finset.mem_toList.mpr hpr, decide_eq_true hR⟩
  have hfin : (sign, (⟨α.1, pr.2⟩ : PacketLabel m)) ∈
      (R₀.labels.toList.flatMap (derivSymbolFiberLabels V S p π q)).toFinset :=
    List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨(sign, α), Finset.mem_toList.mpr hα, hlist⟩)
  have hsym : (sign, (⟨α.1, pr.2⟩ : PacketLabel m)) ∈
      (derivSymbolRequest V S p π q R₀).labels := by
    unfold derivSymbolRequest
    exact Finset.mem_union.mpr (Or.inl hfin)
  exact requestedTail_mem_labels q _ hsym

/- Proof sketch. Domain of a label: the tail domain at the label intersected with the
tail and symbol domains of the contributing mixed fiber pairs (`Set.univ` factors for
non-contributing pairs, whose raws are zero). Raws: `liftedJetEvaluation` of the tail
evaluation at `[slot]` (`PacketCalculus.LiftedDerivatives`), plus `rawProductEvaluation` of the
weighted tail evaluations and the symbol evaluations (`liftedEvaluation_restrict`), added by
`liftedAdd_liftedEvaluation`, transported along `derivAtlas_spec`; at levels `≤ p` only the
slot derivative. Jets set to `0` off the domain. `lift`: the common `E.lift sign j`.
`requested`/`domain_uses`: requested labels and uses of `R` are in the tail request, their
contributing fiber labels/uses in the tail and symbol requests (`derivTailRequest`,
`derivSymbolRequest`), and the symbols' requested parts contain their request labels. -/
/-- Tail and symbol evaluations give an evaluation of the derivative tail on its requested part.
Source: 04-calculus.tex:93–109,245–268,356–402. -/
theorem derivEvaluation_exists (R : PacketRequest m n k b) {W : PacketRequest m n k b}
    {Tst : PacketTest F n b W} {E : PacketEvaluation C Tst}
    (L : TailEvalOn (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)) (σ q h).atlas E) :
    ∃ L' : TailEvalOn (tailRequested p π R) (derivAtlas T slot σ) E,
      DerivEvalSpec π T.atlas σ (derivAtlas T slot σ) L Ls L' ∧
        DerivEvalDomains π T.atlas σ (derivAtlas T slot σ) L Ls L' := by
  classical
  let V : PacketAtlas Tag F n b := T.atlas
  let S : Fin m → PacketAtlas Tag F n b := symAtlas T.atlas σ
  let dom : Bool → PacketLabel m → Set ℂ := fun sign α =>
    L.domain sign α ∩
      Set.iInter fun q : Fin m =>
        if hq : p ≤ q then
          if hlt : q.val < α.1.val then
            Set.iInter fun pr : Space α.1.val × Space α.1.val =>
              Set.iInter fun _hpr : pr ∈ mixedFiber V S p π q sign α.1 α.2 =>
                (if UnderPrefix p π ⟨α.1, pr.1⟩ then L.domain sign ⟨α.1, pr.1⟩ else Set.univ) ∩
                (if UnderPrefix q 0 ⟨α.1, pr.2⟩ then (Ls q hq).domain sign ⟨α.1, pr.2⟩ else Set.univ)
          else
            Set.univ
        else
          Set.univ
  have mem_dom (sign : Bool) (α : PacketLabel m) (z : ℂ) :
      z ∈ dom sign α ↔
        z ∈ L.domain sign α ∧
          (∀ (q : Fin m) (hq : p ≤ q) (hlt : q.val < α.1.val)
            (pr : Space α.1.val × Space α.1.val)
            (_hpr : pr ∈ mixedFiber V S p π q sign α.1 α.2),
            UnderPrefix p π ⟨α.1, pr.1⟩ → z ∈ L.domain sign ⟨α.1, pr.1⟩) ∧
          (∀ (q : Fin m) (hq : p ≤ q) (hlt : q.val < α.1.val)
            (pr : Space α.1.val × Space α.1.val)
            (_hpr : pr ∈ mixedFiber V S p π q sign α.1 α.2),
            UnderPrefix q 0 ⟨α.1, pr.2⟩ → z ∈ (Ls q hq).domain sign ⟨α.1, pr.2⟩) := by
    constructor
    · intro hz
      rcases hz with ⟨hzL, hzI⟩
      refine ⟨hzL, ?_, ?_⟩
      · intro q hq hlt pr hpr hU
        have hzq : z ∈ (if hlt : q.val < α.1.val then
            Set.iInter fun pr : Space α.1.val × Space α.1.val =>
              Set.iInter fun _hpr : pr ∈ mixedFiber V S p π q sign α.1 α.2 =>
                (if UnderPrefix p π ⟨α.1, pr.1⟩ then L.domain sign ⟨α.1, pr.1⟩ else Set.univ) ∩
                (if UnderPrefix q 0 ⟨α.1, pr.2⟩ then (Ls q hq).domain sign ⟨α.1, pr.2⟩ else Set.univ)
            else Set.univ) := by
          have hzq0 := Set.mem_iInter.mp hzI q
          rw [dite_eq_left hq] at hzq0
          exact hzq0
        rw [dite_eq_left hlt] at hzq
        have hzpr := Set.mem_iInter.mp hzq pr
        have hzpr' := Set.mem_iInter.mp hzpr hpr
        rw [ite_eq_left hU] at hzpr'
        exact hzpr'.1
      · intro q hq hlt pr hpr hRp
        have hzq : z ∈ (if hlt : q.val < α.1.val then
            Set.iInter fun pr : Space α.1.val × Space α.1.val =>
              Set.iInter fun _hpr : pr ∈ mixedFiber V S p π q sign α.1 α.2 =>
                (if UnderPrefix p π ⟨α.1, pr.1⟩ then L.domain sign ⟨α.1, pr.1⟩ else Set.univ) ∩
                (if UnderPrefix q 0 ⟨α.1, pr.2⟩ then (Ls q hq).domain sign ⟨α.1, pr.2⟩ else Set.univ)
            else Set.univ) := by
          have hzq0 := Set.mem_iInter.mp hzI q
          rw [dite_eq_left hq] at hzq0
          exact hzq0
        rw [dite_eq_left hlt] at hzq
        have hzpr := Set.mem_iInter.mp hzq pr
        have hzpr' := Set.mem_iInter.mp hzpr hpr
        rw [ite_eq_left hRp] at hzpr'
        exact hzpr'.2
    · intro hz
      rcases hz with ⟨hzL, hzU, hzR⟩
      refine ⟨hzL, Set.mem_iInter.mpr fun q => ?_⟩
      by_cases hq : p ≤ q
      · rw [dite_eq_left hq]
        by_cases hlt : q.val < α.1.val
        · rw [dite_eq_left hlt]
          refine Set.mem_iInter.mpr fun pr => Set.mem_iInter.mpr fun hpr => ?_
          refine ⟨?_, ?_⟩
          · by_cases hU : UnderPrefix p π ⟨α.1, pr.1⟩
            · rw [ite_eq_left hU]
              exact hzU q hq hlt pr hpr hU
            · rw [ite_eq_right hU]
              exact Set.mem_univ _
          · by_cases hRp : UnderPrefix q 0 ⟨α.1, pr.2⟩
            · rw [ite_eq_left hRp]
              exact hzR q hq hlt pr hpr hRp
            · rw [ite_eq_right hRp]
              exact Set.mem_univ _
        · rw [dite_eq_right hlt]
          exact Set.mem_univ _
      · rw [dite_eq_right hq]
        exact Set.mem_univ _
  let tagOf : Bool → PacketLabel m → Tag := fun sign α =>
    if h : α.1.val < m then E.lift sign ⟨α.1.val, h⟩ else E.terminalLift sign
  let rawInner : ∀ sign α,
      {E : LiftedEvaluation (derivRaw V S p π slot sign α) (dom sign α) Tst.input //
        E.lift = tagOf sign α} :=
    fun sign α => by
      have hslot : (L.raw sign α).lift = tagOf sign α := by
        by_cases h : α.1.val < m
        · have hL := L.lift sign ⟨α.1.val, h⟩ α.2
          have hlab : (⟨Fin.castSucc ⟨α.1.val, h⟩, α.2⟩ : PacketLabel m) = α := by
            cases α with
            | mk j β =>
              cases show j = Fin.castSucc ⟨j.val, h⟩ from Fin.ext rfl
              rfl
          rw [hlab] at hL
          have htag : tagOf sign α = E.lift sign ⟨α.1.val, h⟩ := by
            unfold tagOf
            rw [dite_eq_left h]
          exact hL.trans htag.symm
        · have htag : tagOf sign α = E.terminalLift sign := by
            unfold tagOf
            rw [dite_eq_right h]
          exact (tailEvalOn_terminal_raw_lift L sign α h).trans htag.symm
      by_cases hle : α.1.val ≤ p.val
      · have hfun : derivRaw V S p π slot sign α =
            derivSlotTerm V slot sign α := by
          simp only [derivRaw, ite_eq_left hle]
        have hsub : dom sign α ⊆ L.domain sign α := Set.inter_subset_left
        let slotS := slotTermEval V slot sign α (tagOf sign α) (L.raw sign α) hslot hsub
        exact ⟨castFunctionEvaluation hfun.symm slotS.1, by
          rw [castFunctionEvaluation_lift]
          exact slotS.2⟩
      · have hfactorL (μ : Space α.1.val) :
            (L.raw sign ⟨α.1, μ⟩).lift = tagOf sign α := by
          by_cases h : α.1.val < m
          · have hfin : α.1 = Fin.castSucc ⟨α.1.val, h⟩ := Fin.ext rfl
            have hL := L.lift sign ⟨α.1.val, h⟩ μ
            have hlab : (⟨Fin.castSucc ⟨α.1.val, h⟩, μ⟩ : PacketLabel m) = ⟨α.1, μ⟩ := by
              cases hfin
              rfl
            rw [hlab] at hL
            have htag : tagOf sign α = E.lift sign ⟨α.1.val, h⟩ := by
              unfold tagOf
              rw [dite_eq_left h]
            exact hL.trans htag.symm
          · have htag : tagOf sign α = E.terminalLift sign := by
              unfold tagOf
              rw [dite_eq_right h]
            have hnot : ¬ (⟨α.1, μ⟩ : PacketLabel m).1.val < m := h
            exact (tailEvalOn_terminal_raw_lift L sign ⟨α.1, μ⟩ hnot).trans htag.symm
        have hfactorS (q : Fin m) (hq : p ≤ q) (μ : Space α.1.val) :
            ((Ls q hq).raw sign ⟨α.1, μ⟩).lift = tagOf sign α := by
          by_cases h : α.1.val < m
          · have hfin : α.1 = Fin.castSucc ⟨α.1.val, h⟩ := Fin.ext rfl
            have hL := (Ls q hq).lift sign ⟨α.1.val, h⟩ μ
            have hlab : (⟨Fin.castSucc ⟨α.1.val, h⟩, μ⟩ : PacketLabel m) = ⟨α.1, μ⟩ := by
              cases hfin
              rfl
            rw [hlab] at hL
            have htag : tagOf sign α = E.lift sign ⟨α.1.val, h⟩ := by
              unfold tagOf
              rw [dite_eq_left h]
            exact hL.trans htag.symm
          · have htag : tagOf sign α = E.terminalLift sign := by
              unfold tagOf
              rw [dite_eq_right h]
            have hnot : ¬ (⟨α.1, μ⟩ : PacketLabel m).1.val < m := h
            exact (tailEvalOn_terminal_raw_lift (Ls q hq) sign ⟨α.1, μ⟩ hnot).trans htag.symm
        have fold : ∀ qs : List (Fin m),
            (∀ q ∈ qs, p ≤ q ∧ q.val < α.1.val) →
            {E : LiftedEvaluation
                (qs.foldr (fun q acc => liftedAdd
                  (liftedRawProduct (weightFamily V p π q)
                    (prefixFamily (S q) q 0) sign α.1 α.2) acc)
                  (liftedConstant Tag (n + k) 0))
                (dom sign α) Tst.input // E.lift = tagOf sign α} := by
          intro qs
          induction qs with
          | nil =>
              intro _
              exact ⟨constantOn 0 (tagOf sign α) (dom sign α) Tst.input, constantOn_lift _ _ _ _⟩
          | cons q qs ih =>
              intro hqs
              have hqP : p ≤ q ∧ q.val < α.1.val := hqs q (List.mem_cons_self (a := q))
              have htail := ih (fun q' hq' => hqs q' (List.mem_cons_of_mem q hq'))
              let A := weightFamily V p π q
              let B := prefixFamily (S q) q 0
              have leftEval : ∀ pr : RawProductIndex A B sign α.1 α.2,
                  {E : LiftedEvaluation (A.raw sign ⟨α.1, pr.val.1⟩) (dom sign α) Tst.input //
                    E.lift = tagOf sign α} := by
                intro pr
                by_cases hU : UnderPrefix p π ⟨α.1, pr.val.1⟩
                · have hraw : A.raw sign ⟨α.1, pr.val.1⟩ =
                      liftedMul (liftedConstant Tag (n + k)
                        (((⟨α.1, pr.val.1⟩ : PacketLabel m).2 ⟨q.val, hqP.2⟩ : ℝ) : ℂ))
                        (V.raw sign ⟨α.1, pr.val.1⟩) := by
                    simp only [A, weightFamily]
                    rw [dite_eq_left ⟨hqP.2, hU⟩]
                  have hsubL : dom sign α ⊆ L.domain sign ⟨α.1, pr.val.1⟩ := by
                    intro z hz
                    exact ((mem_dom sign α z).mp hz).2.1 q hqP.1 hqP.2 pr.val pr.property hU
                  refine ⟨castFunctionEvaluation hraw.symm
                      (constMulEval (((⟨α.1, pr.val.1⟩ : PacketLabel m).2 ⟨q.val, hqP.2⟩ : ℝ) : ℂ)
                        (restrictTo (L.raw sign ⟨α.1, pr.val.1⟩) hsubL)), ?_⟩
                  rw [castFunctionEvaluation_lift, constMulEval_lift, restrictTo_lift]
                  exact hfactorL pr.val.1
                · have hraw : A.raw sign ⟨α.1, pr.val.1⟩ = liftedConstant Tag (n + k) 0 := by
                    simp only [A, weightFamily]
                    rw [dite_eq_right]
                    intro h
                    exact hU h.2
                  refine ⟨castFunctionEvaluation hraw.symm
                      (constantOn 0 (tagOf sign α) (dom sign α) Tst.input), ?_⟩
                  rw [castFunctionEvaluation_lift, constantOn_lift]
              have rightEval : ∀ pr : RawProductIndex A B sign α.1 α.2,
                  {E : LiftedEvaluation (B.raw sign ⟨α.1, pr.val.2⟩) (dom sign α) Tst.input //
                    E.lift = tagOf sign α} := by
                intro pr
                by_cases hRp : UnderPrefix q 0 ⟨α.1, pr.val.2⟩
                · have hraw : B.raw sign ⟨α.1, pr.val.2⟩ =
                      ((σ q hqP.1).atlas).raw sign ⟨α.1, pr.val.2⟩ := by
                    simp only [B, prefixFamily, ite_eq_left hRp]
                    simp only [S, symAtlas, dite_eq_left hqP.1]
                  have hsubS : dom sign α ⊆ (Ls q hqP.1).domain sign ⟨α.1, pr.val.2⟩ := by
                    intro z hz
                    exact ((mem_dom sign α z).mp hz).2.2 q hqP.1 hqP.2 pr.val pr.property hRp
                  refine ⟨castFunctionEvaluation hraw.symm
                      (restrictTo ((Ls q hqP.1).raw sign ⟨α.1, pr.val.2⟩) hsubS), ?_⟩
                  rw [castFunctionEvaluation_lift, restrictTo_lift]
                  exact hfactorS q hqP.1 pr.val.2
                · have hraw : B.raw sign ⟨α.1, pr.val.2⟩ = liftedConstant Tag (n + k) 0 := by
                    simp only [B, prefixFamily, ite_eq_right hRp]
                  refine ⟨castFunctionEvaluation hraw.symm
                      (constantOn 0 (tagOf sign α) (dom sign α) Tst.input), ?_⟩
                  rw [castFunctionEvaluation_lift, constantOn_lift]
              let lefts := fun pr => (leftEval pr).1
              let rights := fun pr => (rightEval pr).1
              let leftLifts := fun pr => (leftEval pr).2
              let rightLifts := fun pr => (rightEval pr).2
              let hprod :=
                rawProductEvaluation A B sign α.1 α.2 (dom sign α) Tst.input (tagOf sign α)
                  lefts rights leftLifts rightLifts
              have hprodL : hprod.lift = tagOf sign α :=
                rawProductEvaluation_lift A B sign α.1 α.2 (dom sign α) Tst.input (tagOf sign α)
                  lefts rights leftLifts rightLifts
              have hAB : liftedRawProduct A B sign α.1 α.2 =
                  liftedRawProduct (weightFamily V p π q) (prefixFamily (S q) q 0) sign α.1 α.2 := rfl
              refine ⟨addEval (castFunctionEvaluation hAB hprod) htail.1
                  (by rw [castFunctionEvaluation_lift, hprodL, htail.2])
                  (Set.subset_inter (Set.Subset.refl _) (Set.Subset.refl _)), ?_⟩
              rw [addEval_lift, castFunctionEvaluation_lift, hprodL]
        let qs := ((bandsFrom p).toList.filter fun q => q.val < α.1.val)
        have hqsFull : ∀ q ∈ qs, p ≤ q ∧ q.val < α.1.val := by
          intro q hq
          obtain ⟨hqb, hqlt⟩ := List.mem_filter.mp hq
          exact ⟨(Finset.mem_filter.mp (Finset.mem_toList.mp hqb)).2, of_decide_eq_true hqlt⟩
        have mixed := fold qs hqsFull
        have hm : (qs.foldr (fun q acc => liftedAdd
              (liftedRawProduct (weightFamily V p π q) (prefixFamily (S q) q 0) sign α.1 α.2) acc)
              (liftedConstant Tag (n + k) 0)) =
            mixedRaw V S p π sign α := rfl
        have hsub : dom sign α ⊆ L.domain sign α := Set.inter_subset_left
        let slotS := slotTermEval V slot sign α (tagOf sign α) (L.raw sign α) hslot hsub
        have hslotE : slotS.1.lift = tagOf sign α := slotS.2
        let mixedE := castFunctionEvaluation hm mixed.1
        have hmixedE : mixedE.lift = tagOf sign α := by
          rw [castFunctionEvaluation_lift]
          exact mixed.2
        have hfun : derivRaw V S p π slot sign α =
            liftedAdd (derivSlotTerm V slot sign α) (mixedRaw V S p π sign α) := by
          simp only [derivRaw, ite_eq_right hle]
        exact ⟨castFunctionEvaluation hfun.symm
            (addEval slotS.1 mixedE (hslotE.trans hmixedE.symm)
              (Set.subset_inter (Set.Subset.refl _) (Set.Subset.refl _))), by
          rw [castFunctionEvaluation_lift, addEval_lift]
          exact hslotE⟩
  have lateSymbols : ∀ᶠ u in Filter.atTop, ∀ q (hq : p ≤ q),
      (Ls q hq).coverageThreshold.Ready Tst.path u :=
    Filter.eventually_all.mpr fun q => Filter.eventually_all.mpr fun hq => (Ls q hq).coverage_ready
  obtain ⟨H, late, pay⟩ := exists_path_threshold_of_eventually Tst.path
    (L.coverage_ready.and lateSymbols)
  refine ⟨{
    room := ⟨L.room.ordinary, L.room.path, L.room.angles⟩
    coverageThreshold := H
    coverage_ready := late
    domain := dom
    domain_open := by
      intro sign α
      dsimp only [dom]
      refine (L.domain_open sign α).inter (isOpen_iInter_of_finite fun q => ?_)
      split_ifs with hq hlt
      · refine isOpen_biInter_finset fun pr _ => IsOpen.inter ?_ ?_
        · split_ifs
          · exact L.domain_open _ _
          · exact isOpen_univ
        · split_ifs
          · exact (Ls q hq).domain_open _ _
          · exact isOpen_univ
      · exact isOpen_univ
      · exact isOpen_univ
    raw := fun sign α =>
      castFunctionEvaluation ((derivAtlas_spec T slot σ).2.2.2 sign α).symm
        (zeroOff (rawInner sign α).1)
    lift := by
      intro sign j β
      have hv : (⟨Fin.castSucc j, β⟩ : PacketLabel m).1.val < m := by
        rw [Fin.val_castSucc]
        exact j.isLt
      have htag : tagOf sign ⟨Fin.castSucc j, β⟩ = E.lift sign j := by
        simp only [tagOf, dite_eq_left hv]
        exact congrArg (E.lift sign) (Fin.ext (Fin.val_castSucc j))
      rw [castFunctionEvaluation_lift, zeroOff_lift]
      exact (rawInner sign ⟨Fin.castSucc j, β⟩).2.trans htag
    terminal_lift := by
      intro sign ν
      have htag : tagOf sign (PacketLabel.leaf m ν) = E.terminalLift sign := by
        unfold tagOf
        have hnot : ¬ (PacketLabel.leaf m ν).1.val < m := by
          have hval : (PacketLabel.leaf m ν).1.val = m := rfl
          rw [hval]
          exact lt_irrefl m
        rw [dite_eq_right hnot]
      rw [castFunctionEvaluation_lift, zeroOff_lift]
      exact (rawInner sign (PacketLabel.leaf m ν)).2.trans htag
    requested := by
      intro sign j β hlab
      have hsplit : (sign, ⟨j.castSucc, β⟩) ∈ R.labels ∨
          (sign, ⟨j.castSucc, β⟩) ∈
            ({(true, ⟨p.castSucc, π⟩), (false, ⟨p.castSucc, π⟩)} : Finset (Bool × PacketLabel m)) := by
        simpa only [tailRequested, Finset.mem_union] using hlab
      intro z hz
      have rootOf (b : Bool) (hEq : (sign, (⟨j.castSucc, β⟩ : PacketLabel m)) =
          (b, (⟨p.castSucc, π⟩ : PacketLabel m))) :
          z ∈ dom sign ⟨j.castSucc, β⟩ := by
        have hmem :=
          hEq.symm ▸ tailRequested_root p π (derivTailRequest V S p π slot R) b
        refine (mem_dom sign ⟨j.castSucc, β⟩ z).mpr
          ⟨L.requested sign j β hmem ⟨hz.1, hz.2.1, (pay z.re hz.2.2).1⟩, ?_, ?_⟩
        · intro q hq hlt _pr _hpr _hU
          have hjv : j.val = p.val := by
            have hv := congrArg Fin.val (congrArg Sigma.fst (congrArg Prod.snd hEq))
            simpa [Fin.val_castSucc] using hv
          have hltv : q.val < j.val := by simpa [Fin.val_castSucc] using hlt
          exact absurd (lt_of_lt_of_le hltv (hjv.symm ▸ Fin.le_iff_val_le_val.mp hq)) (lt_irrefl _)
        · intro q hq hlt _pr _hpr _hRp
          have hjv : j.val = p.val := by
            have hv := congrArg Fin.val (congrArg Sigma.fst (congrArg Prod.snd hEq))
            simpa [Fin.val_castSucc] using hv
          have hltv : q.val < j.val := by simpa [Fin.val_castSucc] using hlt
          exact absurd (lt_of_lt_of_le hltv (hjv.symm ▸ Fin.le_iff_val_le_val.mp hq)) (lt_irrefl _)
      rcases hsplit with hRlab | hroot
      · have hLlab : (sign, ⟨j.castSucc, β⟩) ∈
            (tailRequested p π (derivTailRequest V S p π slot R)).labels :=
          label_mem_derivOutput (p := p) (π := π) slot V S R hRlab
        refine (mem_dom sign ⟨j.castSucc, β⟩ z).mpr ⟨L.requested sign j β hLlab ⟨hz.1, hz.2.1, (pay z.re hz.2.2).1⟩, ?_, ?_⟩
        · intro q hq hlt pr hpr hU
          have hfacL := tailFiber_mem (p := p) (π := π) slot V S R hRlab hq hlt hpr hU
          exact L.requested sign j pr.1 hfacL ⟨hz.1, hz.2.1, (pay z.re hz.2.2).1⟩
        · intro q hq hlt pr hpr hRp
          have hfacS := symbolFiber_mem (p := p) (π := π) V S R hRlab hq hlt hpr hRp
          exact (Ls q hq).requested sign j pr.2 hfacS ⟨hz.1, hz.2.1, (pay z.re hz.2.2).2 q hq⟩
      · have hroot' :
            (sign, (⟨j.castSucc, β⟩ : PacketLabel m)) = (true, (⟨p.castSucc, π⟩ : PacketLabel m)) ∨
            (sign, (⟨j.castSucc, β⟩ : PacketLabel m)) = (false, (⟨p.castSucc, π⟩ : PacketLabel m)) := by
          simpa only [Finset.mem_insert, Finset.mem_singleton] using hroot
        rcases hroot' with hEq | hEq
        · exact rootOf true hEq
        · exact rootOf false hEq
    domain_uses := by
      rintro ⟨usign, ulab, ubg, uowner, uregion⟩ hu hbg hguard
      cases hbg
      let u : PacketDomainUse m := ⟨usign, ulab, none, uowner, uregion⟩
      have huTail : u ∈ (derivTailRequest V S p π slot R).domainUses := by
        unfold derivTailRequest
        exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
          (List.mem_append.mpr (Or.inl hu)))))
      intro z hz
      refine (mem_dom usign ulab z).mpr ⟨L.domain_uses u huTail rfl hguard ⟨hz.1, hz.2.1, (pay z.re hz.2.2).1⟩, ?_, ?_⟩
      · intro q hq hlt pr hpr hU
        have hleftList : (usign, (⟨ulab.1, pr.1⟩ : PacketLabel m)) ∈
            derivTailFiberLabels V S p π (usign, ulab) := by
          unfold derivTailFiberLabels
          refine List.mem_flatMap.mpr ⟨q, ?_, ?_⟩
          · exact List.mem_filter.mpr ⟨Finset.mem_toList.mpr (le_bands (p := p) hq), decide_eq_true hlt⟩
          · refine List.mem_map.mpr ⟨pr, ?_, rfl⟩
            exact List.mem_filter.mpr ⟨Finset.mem_toList.mpr hpr, decide_eq_true hU⟩
        let uL : PacketDomainUse m := ⟨usign, ⟨ulab.1, pr.1⟩, none, uowner, uregion⟩
        have huL : uL ∈ (derivTailRequest V S p π slot R).domainUses := by
          unfold derivTailRequest
          refine List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
            (List.mem_append.mpr (Or.inr ?_)))))
          refine List.mem_flatMap.mpr ⟨u, hu, ?_⟩
          exact List.mem_map.mpr ⟨(usign, (⟨ulab.1, pr.1⟩ : PacketLabel m)), hleftList, rfl⟩
        exact L.domain_uses uL huL rfl hguard ⟨hz.1, hz.2.1, (pay z.re hz.2.2).1⟩
      · intro q hq hlt pr hpr hRp
        have hrightList : (usign, (⟨ulab.1, pr.2⟩ : PacketLabel m)) ∈
            derivSymbolFiberLabels V S p π q (usign, ulab) := by
          unfold derivSymbolFiberLabels
          rw [ite_eq_left hlt]
          refine List.mem_map.mpr ⟨pr, ?_, rfl⟩
          exact List.mem_filter.mpr ⟨Finset.mem_toList.mpr hpr, decide_eq_true hRp⟩
        let uS : PacketDomainUse m := ⟨usign, ⟨ulab.1, pr.2⟩, none, uowner, uregion⟩
        have huS0 : uS ∈ (derivSymbolRequest V S p π q R).domainUses := by
          unfold derivSymbolRequest
          refine List.mem_append.mpr (Or.inl ?_)
          refine List.mem_flatMap.mpr ⟨u, hu, ?_⟩
          exact List.mem_map.mpr ⟨(usign, (⟨ulab.1, pr.2⟩ : PacketLabel m)), hrightList, rfl⟩
        have huS : uS ∈ (requestedTailRequest q (derivSymbolRequest V S p π q R)).domainUses := by
          rw [requestedTail_domainUses]
          exact huS0
        exact (Ls q hq).domain_uses uS huS rfl hguard ⟨hz.1, hz.2.1, (pay z.re hz.2.2).2 q hq⟩
  }, ?_, fun sign α z => mem_dom sign α z⟩
  constructor
  · intro sign α z hz
    have hz' := (mem_dom sign α z).mp hz
    refine ⟨hz'.1, ?_⟩
    intro q hq hlt pr hpr hU hRp
    exact ⟨hz'.2.1 q hq hlt pr hpr hU, hz'.2.2 q hq hlt pr hpr hRp⟩
  · intro sign α word z hz
    rw [castFunctionEvaluation_jet, zeroOff_jet_out]
    exact hz

end

end Hilbert16.OwningSymbols
