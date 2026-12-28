import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context2
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.RecipeOverlayFrameEstimates
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeedRecipe
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.FramePackage.WithContext
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesLeft
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.Atom
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Plan
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-!
# Polynomial frame estimates on one seeded family

Source: 03-separation.tex:78–112,149–204; 04-calculus.tex:95–127,245–313.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

private theorem packetEvaluationCoreCastLift
    {C Q : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (h : C = Q) (E : PacketEvaluation C T) :
    (cast (congrArg (fun P => PacketEvaluation P T) h) E).lift = E.lift := by
  cases h
  rfl

/-- The polynomial evaluation of the inputs' recipe results, on the frame overlay of `R`.
The inputs' results are the recipe targets at `Q R`, transported along the core equalities,
and the context evaluation is the given one. Source: 03-separation.tex:78–112;
04-calculus.tex:95–127,245–313. -/
private def framePolyFamilyPolynomialSeed
    {C : PacketCore Tag F n b} {β : Type} {Src : β → SeededFrameAtom C}
    {prepare : PacketRequest m n k b → PacketRequest m n k b}
    {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)}
    {ι : Type} {W : ι → FrameAtom C}
    (recipe : ∀ i, SeedRecipe Src prepare refines (W i))
    (A : PacketTuple C s) (index : Fin s → ι)
    (hindex : ∀ e, (W (index e)).core = A.core e)
    (p : PacketPolynomial s)
    (Q : PacketRequest m n k b → PacketRequest m n k b)
    (hQ : ∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines (Q R))
    (R O : PacketRequest m n k b)
    (hPO : (prepare (Q R)).Refines O)
    (hR : R.Refines O)
    {κ : Type} {Tfam : ControlledPacketTests F b O κ} (i : κ)
    (E : PacketEvaluation C (Tfam.test i))
    (Es : ∀ e (x : Fin (recipe (index e)).sourceCount),
      PacketEvaluation (Src ((recipe (index e)).source x)).core (Tfam.test i))
    (hEs : ∀ e x sign j, (Es e x).lift sign j = E.lift sign j) :
    {out : PacketEvaluation (framePolyCore A p)
        ((Tfam.test i).weaken (PacketRequest.frameOverlay_refines_right hR)) //
      ∀ sign j, out.lift sign j = E.lift sign j} := by
  let T := Tfam.test i
  let X := Q R
  let hXO : X.Refines O := (refines X).trans hPO
  let hbaseO : (X.frameOverlay O).Refines O :=
    PacketRequest.frameOverlay_refines_right hXO
  let Tbase := T.weaken hbaseO
  let hsrc : (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines
      (X.frameOverlay O) := by
    have h := PacketRequest.overlay_refines_left (hQ R) hXO
    have hn : (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).normalizations ⊆
        X.normalizations := (hQ R).2.2.2.2.2.2.2.1
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, hn,
      h.2.2.2.2.2.2.2.2⟩
  have hRX : R.Refines X := (polyTransitionClosure_refines A p R).trans
    ((polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p R)).trans (hQ R))
  have hWbase := PacketRequest.frameOverlay_mono_left O hRX
  have hlabels : (R.frameOverlay O).labels ⊆ (polyTransitionClosure A p R).labels := by
    simpa [PacketRequest.frameOverlay, PacketRequest.overlay] using
      (polyTransitionClosure_refines A p R).1
  have huses : ∀ u ∈ (R.frameOverlay O).domainUses,
      u ∈ (polyTransitionClosure A p R).domainUses := by
    simpa [PacketRequest.frameOverlay, PacketRequest.overlay] using
      (polyTransitionClosure_refines A p R).2.2.2.1
  let inputRaw : ∀ e, PacketEvaluation (W (index e)).core Tbase := fun e =>
    (recipe (index e)).target X O hPO T E (fun x => Es e x)
      (fun x sign j => hEs e x sign j)
  let inputResult : ∀ e, PacketEvaluation (A.core e) Tbase := fun e =>
    cast (congrArg (fun P => PacketEvaluation P Tbase) (hindex e)) (inputRaw e)
  have inputBands : ∀ e sign j, (inputResult e).lift sign j = E.lift sign j := by
    intro e sign j
    exact (congrFun (congrFun (packetEvaluationCoreCastLift (hindex e) (inputRaw e)) sign) j).trans
      ((recipe (index e)).target_lifts X O hPO T E (fun x => Es e x)
        (fun x sign j => hEs e x sign j) sign j)
  let contextResult := E.weaken hbaseO
  have bands : ∀ e, (inputResult e).lift = contextResult.lift := fun e => funext fun sign =>
    funext fun j => inputBands e sign j
  let baseEval := polyOrdinaryEvaluationOn A p (polyTransitionClosure A p R) hWbase hlabels huses
    hsrc.1 hsrc.2.2.2.1 hsrc.2.2.2.2.2.2.2.2.2.2.2.2.1 Tbase contextResult inputResult bands
  exact ⟨framePolyEvaluation A p baseEval (contextResult.weaken hWbase)
    (fun e => (inputResult e).weaken hWbase), fun _ _ => rfl⟩

/- Use `L.estimates` on the tuple indexed by `Fin.cons none (some ∘ index)`.
Assemble its source evaluations from the context seed and the input recipe seeds.
Apply `hrule` with one output, `pick := none`, and a seed obtained by evaluating
the polynomial of the recipe results. The returned bounds, common lifts and
growth give the three conclusions, with no change to the family. -/
/-- On a planned context family carrying the context and input recipe seeds, the
polynomial has differentiated bounds and label growth on the same frame overlay.
The source evaluations and their branches are fixed before the joint estimates.
Source: 03-separation.tex:78–112,149–204; 04-calculus.tex:95–127,245–313. -/
theorem framePolyFamilyState_exists {C : PacketCore Tag F n b} (D : PacketData C)
    {β : Type} (Src : β → SeededFrameAtom C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
    (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
    (p : PacketPolynomial s)
    (Q : PacketRequest m n k b → PacketRequest m n k b) (g : PacketRequest m n k b → ℝ)
    (hQ : ∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines (Q R))
    (hrule : FrameProductRule A p (fun e => L.growthBound (index e)) L.contextGrowthBound Q g)
    (R O : PacketRequest m n k b) (hPO : (prepare (Q R)).Refines O)
    (hR : R.Refines O) (hplanned : ∃ R₀, O = (D.plan R₀).working)
    (κ : Type) (T : ControlledPacketTests F b O κ)
    (E : ∀ i, PacketEvaluation C (T.test i))
    (Ectx : ∀ i, PacketEvaluation (Src L.contextSource).core (T.test i))
    (hctx : ∀ i, (Src L.contextSource).Good O (T.test i) (Ectx i))
    (hctxLift : ∀ i sign j, (Ectx i).lift sign j = (E i).lift sign j)
    (Es : ∀ e x i, PacketEvaluation (Src ((L.recipe (index e)).source x)).core (T.test i))
    (hEs : ∀ e x i, (Src ((L.recipe (index e)).source x)).Good O (T.test i) (Es e x i))
    (hEsLift : ∀ e x i sign j, (Es e x i).lift sign j = (E i).lift sign j) :
    ∃ E' : ∀ i, PacketEvaluation (framePolyCore A p)
        ((T.weaken (PacketRequest.frameOverlay_refines_right hR) rfl).test i),
      Nonempty (DifferentiatedPacketBounds
        (T.weaken (PacketRequest.frameOverlay_refines_right hR) rfl) E') ∧
      (∀ i sign j, (E' i).lift sign j = (E i).lift sign j) ∧
      ∀ K : PacketRequest m n k b, K.Refines (R.frameOverlay O) →
        PacketLabelGrowth (T.weaken (PacketRequest.frameOverlay_refines_right hR) rfl) E' K (g K) := by
  let index' : Fin (s + 1) → Option ι := Fin.cons none (fun e => some (index e))
  let ρ : ∀ e : Fin (s + 1),
      SeedRecipe Src prepare refines (Option.elim (index' e) (FrameAtom.context C) W) :=
    fun e => SeedRecipe.withContext
      (SeedRecipe.context Src prepare refines L.contextSource) L.recipe (index' e)
  let srcPack :
      ∀ e : Fin (s + 1),
        Σ' (ev : ∀ x : Fin (ρ e).sourceCount, ∀ i : κ,
            PacketEvaluation (Src ((ρ e).source x)).core (T.test i)),
          (∀ x i, (Src ((ρ e).source x)).Good O (T.test i) (ev x i)) ∧
          (∀ x i sign j, (ev x i).lift sign j = (E i).lift sign j) :=
    fun e => Fin.cases
      (motive := fun e =>
        Σ' (ev : ∀ x : Fin (ρ e).sourceCount, ∀ i : κ,
            PacketEvaluation (Src ((ρ e).source x)).core (T.test i)),
          (∀ x i, (Src ((ρ e).source x)).Good O (T.test i) (ev x i)) ∧
          (∀ x i sign j, (ev x i).lift sign j = (E i).lift sign j))
      ⟨fun _ i => Ectx i, fun _ i => hctx i, fun _ i sign j => hctxLift i sign j⟩
      (fun e => ⟨fun x i => Es e x i, fun x i => hEs e x i,
        fun x i sign j => hEsLift e x i sign j⟩)
      e
  let E₀' : ∀ e x i, PacketEvaluation (Src ((ρ e).source x)).core (T.test i) :=
    fun e x i => (srcPack e).1 x i
  have hGood : ∀ e x i, (Src ((ρ e).source x)).Good O (T.test i) (E₀' e x i) :=
    fun e x i => (srcPack e).2.1 x i
  have hE₀ : ∀ e x i sign j, (E₀' e x i).lift sign j = (E i).lift sign j :=
    fun e x i sign j => (srcPack e).2.2 x i sign j
  let hX : (Q R).Refines O := (refines (Q R)).trans hPO
  obtain ⟨B, hBgrow, -⟩ :=
    (L.estimates (s + 1) index') (Q R) O hPO hplanned κ T E E₀' hGood hE₀
  let Z : Fin (s + 1) → FrameAtom C :=
    fun e => Option.elim (index' e) (FrameAtom.context C) W
  let seedL : ∀ e i, PacketEvaluation (Z e).core
      ((T.weaken (PacketRequest.frameOverlay_refines_right hX) rfl).test i) :=
    fun e i => (ρ e).target (Q R) O hPO (T.test i) (E i) (fun x => E₀' e x i)
      (fun x => hE₀ e x i)
  have hsl : ∀ e i sign j, (seedL e i).lift sign j = (seedL 0 i).lift sign j := by
    intro e i sign j
    exact ((ρ e).target_lifts (Q R) O hPO (T.test i) (E i) (fun x => E₀' e x i)
      (fun x => hE₀ e x i) sign j).trans
        ((ρ 0).target_lifts (Q R) O hPO (T.test i) (E i) (fun x => E₀' 0 x i)
          (fun x => hE₀ 0 x i) sign j).symm
  have hG1 : ∀ e : Fin s, B.growthBound e.succ = L.growthBound (index e) :=
    fun e => hBgrow e.succ
  have hG0 : B.growthBound 0 = L.contextGrowthBound := hBgrow 0
  let packed : ∀ i, {out : PacketEvaluation (framePolyCore A p)
      ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hR)) //
      ∀ sign j, out.lift sign j = (E i).lift sign j} :=
    fun i => framePolyFamilyPolynomialSeed L.recipe A index hindex p Q hQ R O hPO hR i
      (E i) (fun e x => Es e x i) (fun e x sign j => hEsLift e x i sign j)
  let seedP : ∀ i, PacketEvaluation (framePolyAtom A p).core
      ((T.weaken (PacketRequest.frameOverlay_refines_right hR) rfl).test i) :=
    fun i => (packed i).1
  have hseedPl : ∀ (_e : Fin 1) i sign j,
      (seedP i).lift sign j = (seedL 0 i).lift sign j := by
    intro _ i sign j
    exact ((packed i).2 sign j).trans
      ((ρ 0).target_lifts (Q R) O hPO (T.test i) (E i) (fun x => E₀' 0 x i)
        (fun x => hE₀ 0 x i) sign j).symm
  obtain ⟨B', -, hPoly, -, -, -⟩ :=
    hrule R O hX hR T Z seedL B 0 rfl Fin.succ (fun e => hindex e) hsl hG1 hG0
      (fun _ : Fin 1 => framePolyAtom A p) (fun _ => none) (fun _ i => seedP i)
      (fun _ _ hx => by cases hx) (fun _ _ => rfl) hseedPl
  refine ⟨fun i => B'.evaluation 0 i, ⟨B'.bounds 0⟩, ?_, ?_⟩
  · intro i sign j
    exact ((B'.same_lifts 0 i sign j).trans (hseedPl 0 i sign j)).trans
      ((ρ 0).target_lifts (Q R) O hPO (T.test i) (E i) (fun x => E₀' 0 x i)
        (fun x => hE₀ 0 x i) sign j)
  · intro K hK
    have hg := B'.growth 0 K hK
    rw [congrFun (hPoly 0 rfl) K] at hg
    exact hg

end Hilbert16.FramePolynomial
