import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.ChainFactors
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.CoreTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.FrameCoverage
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawAgreement
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Sources
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.SourceRequirements
/-!
# Finite supported source lists of polynomial raw defects

Source: 03-separation.tex:174–204; 04-calculus.tex:305–313,407–452.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set Filter
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

private def listFlatMapMem {α β : Type*} :
    (L : List α) → (∀ x ∈ L, List β) → List β
  | [], _ => []
  | a :: tl, f => f a List.mem_cons_self ++
      listFlatMapMem tl (fun x hx => f x (List.mem_cons_of_mem a hx))

private theorem listFlatMapMem_length_le {α β : Type*}
    (L : List α) (f : ∀ x ∈ L, List β) (B : ℕ)
    (hB : ∀ x hx, (f x hx).length ≤ B) :
    (listFlatMapMem L f).length ≤ L.length * B := by
  induction L with
  | nil => simp [listFlatMapMem]
  | cons a tl ih =>
    simp only [listFlatMapMem, List.length_append, List.length_cons, Nat.succ_mul]
    have h1 := hB a List.mem_cons_self
    have h2 := ih (fun x hx => f x (List.mem_cons_of_mem a hx))
      (fun x hx => hB x (List.mem_cons_of_mem a hx))
    omega

private theorem listFlatMapMem_map_sum {α β : Type*}
    (L : List α) (f : ∀ x ∈ L, List β) (g : β → ℂ) (h : α → ℂ)
    (hgh : ∀ x hx, ((f x hx).map g).sum = h x) :
    ((listFlatMapMem L f).map g).sum = (L.map h).sum := by
  induction L with
  | nil => simp [listFlatMapMem]
  | cons a tl ih =>
    simp only [listFlatMapMem, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    rw [hgh a List.mem_cons_self,
      ih (fun x hx => f x (List.mem_cons_of_mem a hx))
        (fun x hx => hgh x (List.mem_cons_of_mem a hx))]

private theorem fin_sum_get_eq_list_sum {β : Type*} (L : List β) (g : β → ℂ) :
    (∑ q : Fin L.length, g (L.get q)) = (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    change (∑ q : Fin (tl.length + 1), g ((a :: tl).get q)) = ((a :: tl).map g).sum
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← ih]
    rfl

private def finList {α : Type*} : (N : ℕ) → (Fin N → α) → List α
  | 0, _ => []
  | N + 1, f => f 0 :: finList N (fun q => f q.succ)

private theorem finList_length {α : Type*} : ∀ (N : ℕ) (f : Fin N → α),
    (finList N f).length = N
  | 0, _ => rfl
  | N + 1, f => congrArg (· + 1) (finList_length N (fun q => f q.succ))

private theorem finList_map_sum {α : Type*} : ∀ (N : ℕ) (f : Fin N → α) (g : α → ℂ),
    ((finList N f).map g).sum = ∑ q : Fin N, g (f q)
  | 0, _, _ => by simp [finList]
  | N + 1, f, g => by
    simp only [finList, List.map_cons, List.sum_cons]
    rw [Fin.sum_univ_succ, finList_map_sum N (fun q => f q.succ) g]

/-- A supported product term together with its original input source and unchanged costs. -/
structure FrameProductSourceTerm (A : PacketTuple C s) (p : PacketPolynomial s)
    {Rin Rout : PacketRequest m n k b} {ι : Type}
    {Tin : ControlledPacketTests F b Rin ι} {Tout : ControlledPacketTests F b Rout ι}
    {Ein : ∀ e i, PacketEvaluation (A.core e) (Tin.test i)}
    (Bin : ∀ e, DifferentiatedPacketBounds Tin (Ein e))
    (Eout : ∀ i, PacketEvaluation (framePolyCore A p) (Tout.test i))
    (i : ι) (sign : Bool) (j : Fin m) (H : RateThreshold m) (lam c : ℝ) where
  term : PacketSource (Eout i) sign j H
  inputIdx : Fin s
  origin : PacketSourceIndex (Bin inputIdx).toUniformPacketBounds
  member_eq : origin.member = i
  sign_eq : origin.sign = sign
  band_eq : origin.band = j
  mechanism_eq : HEq term.mechanism
    (frameMechanismMap (D := framePolyCore A p) (fun c => Sum.inr ⟨inputIdx, c⟩) origin.term.mechanism)
  joinIndex_eq : term.mechanism.joinIndex = origin.term.mechanism.joinIndex
  factor : ℂ → ℂ
  /-- The factor includes the indicator of the output source region.
  There it is the actual chain coefficient. The cut preserves costs,
  precision and the number of sources.
  Source: 03-separation.tex:174–205 and 04-calculus.tex:407–452. -/
  value_eq : term.value = fun z => factor z * origin.term.value z
  cost_eq : term.cost = origin.term.cost
  costLower_eq : term.costLower = origin.term.costLower
  precision_eq : term.precision = lam * origin.term.precision
  prefactor_eq : term.prefactor = origin.term.prefactor * Real.exp c
  active_origin : ∀ z ∈ ((Tout.test i).geometry.room sign j).domain,
    H.Ready (Tout.test i).path z.re → term.value z ≠ 0 → z ∈ origin.active

section Overlay

variable (A : PacketTuple C s) (p : PacketPolynomial s)
  (R X O : PacketRequest m n k b)
  (hsrc : (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines X)
  (hXO : X.Refines O) (hRO : R.Refines O) {ι : Type}
  (T : ControlledPacketTests F b O ι)
  (context : ∀ i, PacketEvaluation C
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (source : ∀ e i, PacketEvaluation (A.core e)
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (bands : ∀ e i, (source e i).lift = (context i).lift)
  (Bin : ∀ e, DifferentiatedPacketBounds
    (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) (source e))

/-- The chain reads the prefixes of this output on their joint open domain.
Source: 04-calculus.tex:245–313,407–452. -/
def frameRawChain (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (hα : R.RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (word : List (ComplexDerivativeSlot (n + k))) :
    List (PolyChainFactor n k s j.val (fun β => β ∈ polyRawSourcePrefixes A sign p j.castSucc α)) :=
  polyChainFactors A sign j (T.test i) ((context i).lift sign j)
    (fun β => β ∈ polyRawSourcePrefixes A sign p j.castSucc α)
    (frameRawOperands A p X O hXO T source i sign j α)
    (frameRawOperands_lift A p X O hXO T context source bands i sign j α)
    p α (fun _ h => h) word

include hsrc in
/-- Each chain subword is a derivative requested from the inputs. -/
theorem frameRawChain_subword (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (hα : R.RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ R.derivatives)
    (t : PolyChainFactor n k s j.val (fun β => β ∈ polyRawSourcePrefixes A sign p j.castSucc α))
    (ht : t ∈ frameRawChain A p R X O hXO T context source bands i sign j α hα word) :
    t.subword ∈ X.derivatives := by
  have hRS : R.Refines X := ((polyTransitionClosure_refines A p R).trans
    (polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p R))).trans hsrc
  apply hRS.2.2.1
  exact R.derivatives_sublist word hw t.subword
    (polyChainFactors_provenance A sign j (T.test i) ((context i).lift sign j)
      _ _ _ p α _ word t ht).2.1

/-- The original finite source decomposition of a chain term's input raw. -/
abbrev frameRawChainSources (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (hα : R.RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ R.derivatives)
    (direction : DefectDirection (n + k))
    (t : PolyChainFactor n k s j.val (fun β => β ∈ polyRawSourcePrefixes A sign p j.castSucc α))
    (ht : t ∈ frameRawChain A p R X O hXO T context source bands i sign j α hα word) :=
  (Bin t.inputIdx).sources i sign j (PacketAtom.raw sign ⟨j.castSucc, t.label⟩)
    (Or.inl ⟨t.label, rfl, frameRawSourceRequested A p R X hsrc sign j α hα t.label t.memP⟩) t.subword
    (frameRawChain_subword A p R X O hsrc hXO T context source bands i sign j α hα word hw t ht)
    direction

variable (H : RateThreshold m)
  (hready : ∀ e i v, H.Ready (T.test i).path v → (Bin e).threshold.Ready (T.test i).path v)
  (lam : ℝ) (hlam : 0 < lam) (hlam1 : lam ≤ 1) (c : ℝ)

include hsrc hready in
/-- Each contributing input occurs at this same point on the frame.
Source: 03-separation.tex:115–147,174–205 and 04-calculus.tex:245–313. -/
theorem frameRawPrefixRegion (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (e : Fin s) (β : Space j.val) (hb : β ∈ polyRawSourcePrefixes A sign p j.castSucc α)
    {z : ℂ} (hz : z ∈ (T.test i).mainRegion R H sign j α) :
    z ∈ (T.test i).mainRegion X (Bin e).threshold sign j β := by
  refine ⟨⟨hz.1.1,hz.1.2.1,hready e i _ hz.1.2.2⟩,?_⟩
  have used := frameMainDemand_mono (polyTransitionClosure_refines A p R) hz.2
  exact frameMainDemand_mono hsrc (polyPrefixDemand A p used β hb)

/-- The input overlay keeps the same working backstep. Every active prefix
therefore retains its owner at the same point.
Source: 03-separation.tex:91–147,174–205 and 04-calculus.tex:95–109,245–313. -/
private theorem framePrefixOnOverlay {i : ι} {sign : Bool} {j : Fin m}
    {β : Space j.val} {H₀ : RateThreshold m} {z : ℂ}
    (used : z ∈ (T.test i).mainRegion X H₀ sign j β) :
    z ∈ ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)).mainRegion
      (X.frameOverlay O) H₀ sign j β := by
  have ref := PacketRequest.frameOverlay_refines_right hXO
  refine ⟨⟨?_, used.1.2⟩, mainDemandAt_same_backstep (T.test i) ref rfl used.2⟩
  change z ∈ (((T.test i).weaken ref).geometry.room sign j).belowSide
  rw [(T.test i).weaken_room_of_backstep ref rfl]
  exact used.1.1

/-- Multiply an original input source by one chain coefficient, retaining its provenance. -/
def frameRawProductTerm (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (hα : R.RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ R.derivatives)
    (direction : DefectDirection (n + k))
    (t : PolyChainFactor n k s j.val (fun β => β ∈ polyRawSourcePrefixes A sign p j.castSucc α))
    (ht : t ∈ frameRawChain A p R X O hXO T context source bands i sign j α hα word)
    (q : Fin (frameRawChainSources A p R X O hsrc hXO T context source bands Bin
      i sign j α hα word hw direction t ht).count)
    (hf : ∀ z ∈ ((T.test i).geometry.room sign j).domain, H.Ready (T.test i).path z.re →
      ((frameRawChainSources A p R X O hsrc hXO T context source bands Bin
        i sign j α hα word hw direction t ht).source q).value z ≠ 0 →
      logPlusNorm (((T.test i).mainRegion R H sign j α).indicator t.coef z) ≤ (1 - lam) *
        ((frameRawChainSources A p R X O hsrc hXO T context source bands Bin
          i sign j α hα word hw direction t ht).source q).precision *
        ((frameRawChainSources A p R X O hsrc hXO T context source bands Bin
          i sign j α hα word hw direction t ht).source q).cost z + c) :
    FrameProductSourceTerm A p (Tout := T.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl)
      Bin (frameRawOutput A p R X O hsrc hXO hRO T context source bands) i sign j H lam c := by
  let S := frameRawChainSources A p R X O hsrc hXO T context source bands Bin
    i sign j α hα word hw direction t ht
  let selected := (T.test i).mainRegion R H sign j α
  let factor := selected.indicator t.coef
  let result := frameInputRetainedProduct A p R X O hsrc hXO hRO (T.test i) (context i)
    (fun e => source e i) (fun e => bands e i) t.inputIdx (hready t.inputIdx i)
    (S.source q) factor lam hlam hlam1 c hf
  let dst := Classical.choose result
  have hd := Classical.choose_spec result
  refine
    { term := dst
      inputIdx := t.inputIdx
      origin := ⟨i, sign, j, PacketAtom.raw sign ⟨j.castSucc, t.label⟩,
        Or.inl ⟨t.label, rfl, frameRawSourceRequested A p R X hsrc sign j α hα t.label t.memP⟩, t.subword,
        frameRawChain_subword A p R X O hsrc hXO T context source bands
          i sign j α hα word hw t ht, direction, q⟩
      member_eq := rfl
      sign_eq := rfl
      band_eq := rfl
      mechanism_eq := heq_of_eq hd.1
      joinIndex_eq := ?_
      factor := factor
      value_eq := hd.2.1
      cost_eq := hd.2.2.1
      costLower_eq := hd.2.2.2.1
      precision_eq := hd.2.2.2.2.1
      prefactor_eq := hd.2.2.2.2.2
      active_origin := ?_ }
  · exact (congrArg SourceMechanism.joinIndex hd.1).trans
      (frameMechanismMap_joinIndex (D := framePolyCore A p)
        (fun c => Sum.inr ⟨t.inputIdx, c⟩) (S.source q).mechanism)
  · intro z _ _ active
    have mul : factor z * (S.source q).value z ≠ 0 := by
      exact (congrFun hd.2.1 z) ▸ active
    have atPoint : z ∈ selected := by
      by_contra outside
      exact left_ne_zero_of_mul mul (Set.indicator_of_notMem outside _)
    have inside := frameRawPrefixRegion A p R X O hsrc hXO T source Bin H hready
      i sign j α t.inputIdx t.label t.memP atPoint
    exact ⟨framePrefixOnOverlay X O hXO T inside, right_ne_zero_of_mul mul⟩

/-- At every demanded point the indicator is one and the original
coefficient multiplies the input source.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–452. -/
theorem frameRawProductTerm_value (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (hα : R.RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ R.derivatives)
    (direction : DefectDirection (n + k))
    (t : PolyChainFactor n k s j.val (fun β => β ∈ polyRawSourcePrefixes A sign p j.castSucc α))
    (ht : t ∈ frameRawChain A p R X O hXO T context source bands i sign j α hα word)
    (q : Fin (frameRawChainSources A p R X O hsrc hXO T context source bands Bin
      i sign j α hα word hw direction t ht).count) (hf) (z : ℂ)
    (hz : z ∈ (T.test i).mainRegion R H sign j α) :
    (frameRawProductTerm A p R X O hsrc hXO hRO T context source bands Bin H hready lam
      hlam hlam1 c i sign j α hα word hw direction t ht q hf).term.value z =
      t.coef z * ((frameRawChainSources A p R X O hsrc hXO T context source bands Bin
        i sign j α hα word hw direction t ht).source q).value z := by
  refine (congrFun (frameRawProductTerm A p R X O hsrc hXO hRO T context source bands Bin H
    hready lam hlam hlam1 c i sign j α hα word hw direction t ht q hf).value_eq z).trans ?_
  exact congrArg (· * _) (Set.indicator_of_mem hz t.coef)

include hready hlam hlam1 in
/-- A polynomial raw defect is a uniformly finite list of supported retained products.
Each entry records its input source, costs, precision and activity implication.
The identity and the raw domain are proved together on the output source region.
Source: 03-separation.tex:115–147,174–205 and 04-calculus.tex:245–313,407–452. -/
theorem frameRawSourceList (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (hα : R.RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ R.derivatives)
    (direction : DefectDirection (n + k))
    (hcoef : ∀ t (ht : t ∈ frameRawChain A p R X O hXO T context source bands
        i sign j α hα word)
      (q : Fin (frameRawChainSources A p R X O hsrc hXO T context source bands Bin
        i sign j α hα word hw direction t ht).count),
      ∀ z ∈ ((T.test i).geometry.room sign j).domain, H.Ready (T.test i).path z.re →
        ((frameRawChainSources A p R X O hsrc hXO T context source bands Bin
          i sign j α hα word hw direction t ht).source q).value z ≠ 0 →
        logPlusNorm (((T.test i).mainRegion R H sign j α).indicator t.coef z) ≤ (1 - lam) *
          ((frameRawChainSources A p R X O hsrc hXO T context source bands Bin
            i sign j α hα word hw direction t ht).source q).precision *
          ((frameRawChainSources A p R X O hsrc hXO T context source bands Bin
            i sign j α hα word hw direction t ht).source q).cost z + c) :
    ∃ terms : List (FrameProductSourceTerm A p
        (Tout := T.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl)
        Bin (frameRawOutput A p R X O hsrc hXO hRO T context source bands) i sign j H lam c),
      terms.length ≤ polyChainCount (polyRequestMaxFiberCard A p (polyGrowthLabels R))
        (2 ^ (R.derivatives.sup List.length)) p *
          (Finset.univ.sup fun e : Fin s => (Bin e).sourceCount) ∧
      (∀ z ∈ (T.test i).mainRegion R H sign j α,
        z ∈ (frameRawOutput A p R X O hsrc hXO hRO T context source bands i).domain
          sign ⟨j.castSucc, α⟩ ∧
        liftedDefect ((frameRawOutput A p R X O hsrc hXO hRO T context source bands i).raw
          sign ⟨j.castSucc, α⟩) word direction z = (terms.map fun t => t.term.value z).sum) ∧
      (j.val = 0 → terms.length = 0) := by
  classical
  let CF := frameRawChain A p R X O hXO T context source bands i sign j α hα word
  let products := fun t (ht : t ∈ CF) =>
    finList (frameRawChainSources A p R X O hsrc hXO T context source bands Bin
      i sign j α hα word hw direction t ht).count fun q =>
      frameRawProductTerm A p R X O hsrc hXO hRO T context source bands Bin H hready lam
        hlam hlam1 c i sign j α hα word hw direction t ht q (hcoef t ht q)
  let terms := listFlatMapMem CF products
  refine ⟨terms, ?_, ?_, ?_⟩
  · let Smax := Finset.univ.sup fun e : Fin s => (Bin e).sourceCount
    have hNf := polyMaxFiberCard_le_request A p (mem_polyGrowthLabels hα)
    have hK : word.length ≤ R.derivatives.sup List.length := Finset.le_sup hw
    refine (listFlatMapMem_length_le CF products Smax (fun t ht => ?_)).trans
      (Nat.mul_le_mul_right Smax
        (polyChainFactors_length_le A sign j (T.test i) _ _ _ _
          (polyRequestMaxFiberCard A p (polyGrowthLabels R)) (R.derivatives.sup List.length)
          p α _ hNf word hK))
    rw [finList_length]
    exact ((Bin t.inputIdx).source_count _ _ _ _ _ _ _ _).trans
      (Finset.le_sup (f := fun e : Fin s => (Bin e).sourceCount) (Finset.mem_univ t.inputIdx))
  · intro z hz
    have cover (e : Fin s) := (Bin e).coverage i z ⟨hz.1.2.1,hready e i _ hz.1.2.2⟩
    have occurrence := frameMainDemand_mono (polyTransitionClosure_refines A p R) hz.2
    have out := framePolyOverlay_main A p R X O hsrc hXO hRO (T.test i) (context i)
      (fun e => source e i) (fun e => bands e i) cover occurrence
    refine ⟨out,?_⟩
    let V := frameRawOperands A p X O hXO T source i sign j α
    have original := frameRawOutput_operands A p R X O hsrc hXO hRO T context source bands
      i sign j α out
    have exactChain := framePolyOverlay_raw_defect A p R X O hsrc hXO hRO (T.test i) (context i)
      (fun e => source e i) (fun e => bands e i) sign j
      (fun β => β ∈ polyRawSourcePrefixes A sign p j.castSucc α) V
      (frameRawOperands_lift A p X O hXO T context source bands i sign j α)
      α (fun _ h => h) word direction z
      (polyOperandRegion_open A p (fun e => source e i) sign ⟨j.castSucc,α⟩)
      original hz.1.1.1 out
    refine exactChain.trans (listFlatMapMem_map_sum CF products (fun t => t.term.value z)
      (fun t => chainValue A sign j (T.test i) _ V t direction z) ?_).symm
    intro t ht
    let S := frameRawChainSources A p R X O hsrc hXO T context source bands Bin
      i sign j α hα word hw direction t ht
    have inside := frameRawPrefixRegion A p R X O hsrc hXO T source Bin H hready
      i sign j α t.inputIdx t.label t.memP hz
    rw [finList_map_sum]
    refine (Finset.sum_congr rfl fun q _ => frameRawProductTerm_value A p R X O hsrc hXO hRO T
      context source bands Bin H hready lam hlam hlam1 c i sign j α hα word hw direction
      t ht q (hcoef t ht q) z hz).trans ?_
    rw [← Finset.mul_sum, ← S.exact_sum z (framePrefixOnOverlay X O hXO T inside)]
    rfl
  · intro hj0
    refine Nat.eq_zero_of_le_zero ((listFlatMapMem_length_le CF products 0 (fun t ht => ?_)).trans
      (by simp))
    rw [finList_length]
    exact le_of_eq ((frameRawChainSources A p R X O hsrc hXO T context source bands Bin
      i sign j α hα word hw direction t ht).root_count hj0)

end Overlay

end Hilbert16.FramePolynomial
