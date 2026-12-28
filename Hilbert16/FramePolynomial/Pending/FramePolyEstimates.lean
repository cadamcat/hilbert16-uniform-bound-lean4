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
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.Atom
import Hilbert16.FramePolynomial.Pending.FrameEstimatesTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Recipes
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-!
# Joint estimates of a library extended by a frame polynomial

Source: 03-separation.tex:93–103,149–204; 04-calculus.tex:95–127,245–313,407–429.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/-- A context member keeps its cutoff branch. At the context index (`o = none`, `o' = none`) the context
recipe's result is the context evaluation weakened, and its cutoffs are those of the evaluation. The
indices are variables, so both cores reduce to the context's by substitution; the cutoff functions of
the two members are joined by a heterogeneous equality. -/
private theorem ctx_keep_cutoff {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {β : Type} {Src : β → SeededFrameAtom C}
    {prepare prepare' : PacketRequest m n k b → PacketRequest m n k b}
    {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)}
    {refines' : ∀ R : PacketRequest m n k b, R.Refines (prepare' R)}
    {ι₁ ι₂ : Type} {Vn : ι₁ → FrameAtom C} {W : ι₂ → FrameAtom C} (xc : β)
    (ρn : ∀ i, SeedRecipe Src prepare' refines' (Vn i))
    (ρo : ∀ i, SeedRecipe Src prepare refines (W i))
    (o : Option ι₁) (o' : Option ι₂) (ho : o = none) (ho' : o' = none)
    {R₃ R₄ O : PacketRequest m n k b} (hPO₃ : (prepare' R₃).Refines O)
    (hPO₄ : (prepare R₄).Refines O)
    (Tt : PacketTest F n b O) (Ee : PacketEvaluation C Tt)
    (Es₃ : ∀ y, PacketEvaluation (Src ((SeedRecipe.withContext
      (SeedRecipe.context Src prepare' refines' xc) ρn o).source y)).core Tt)
    (hEs₃ : ∀ y sign j, (Es₃ y).lift sign j = Ee.lift sign j)
    (Es₄ : ∀ y, PacketEvaluation (Src ((SeedRecipe.withContext
      (SeedRecipe.context Src prepare refines xc) ρo o').source y)).core Tt)
    (hEs₄ : ∀ y sign j, (Es₄ y).lift sign j = Ee.lift sign j)
    {R₁ R₂ : PacketRequest m n k b} {T₁ : PacketTest F n b R₁} {T₂ : PacketTest F n b R₂}
    (F₁ : PacketEvaluation (Option.elim o (FrameAtom.context C) Vn).core T₁)
    (F₂ : PacketEvaluation (Option.elim o' (FrameAtom.context C) W).core T₂)
    (hHEq : HEq (fun c => (F₁.cutoff c).lift) (fun c => (F₂.cutoff c).lift))
    (hK : ∀ c, (F₂.cutoff c).lift =
      (((SeedRecipe.withContext (SeedRecipe.context Src prepare refines xc) ρo o').target R₄ O hPO₄ Tt Ee
        Es₄ hEs₄).cutoff c).lift) :
    ∀ c, (F₁.cutoff c).lift =
      (((SeedRecipe.withContext (SeedRecipe.context Src prepare' refines' xc) ρn o).target R₃ O hPO₃ Tt Ee
        Es₃ hEs₃).cutoff c).lift := by
  subst ho
  subst ho'
  intro c
  exact (congrFun (eq_of_heq hHEq) c).trans (hK c)

/-- A specified product rule supplies the estimates for the extended library,
using that same request and growth function throughout the construction.
Source: 03-separation.tex:93–103,149–204; 04-calculus.tex:95–127,245–313,407–429. -/
theorem framePolyEstimates_of_productRule {C : PacketCore Tag F n b} (D : PacketData C)
    {β : Type} (Src : β → SeededFrameAtom C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
    (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
    (p : PacketPolynomial s)
    (Q : PacketRequest m n k b → PacketRequest m n k b)
    (g : PacketRequest m n k b → ℝ)
    (hQ : ∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines (Q R))
    (hJoint : FrameProductRule A p (fun e => L.growthBound (index e)) L.contextGrowthBound Q g) :
      ∀ (prepare' : PacketRequest m n k b → PacketRequest m n k b)
        (refines' : ∀ R : PacketRequest m n k b, R.Refines (prepare' R))
        (hprep : ∀ R, (prepare R).Refines (prepare' R))
        (hQprep : ∀ R, (prepare (Q R)).Refines (prepare' R))
        (ρ : SeedRecipe Src prepare' refines' (framePolyAtom A p))
        (σ : Option (Σ e : Fin s, Fin (L.recipe (index e)).sourceCount) ≃ Fin ρ.sourceCount),
        (∀ e y, ρ.source (σ (some ⟨e, y⟩)) = (L.recipe (index e)).source y) →
        ρ.source (σ none) = L.contextSource →
          ∀ (s' : ℕ) (index' : Fin s' → Option (Option ι)),
          RecipeOverlayFrameEstimates D Src prepare' refines' s'
            (fun e => Option.elim (index' e) (FrameAtom.context C)
              (fun o => Option.elim o (framePolyAtom A p) W))
            (fun e => SeedRecipe.withContext
              (SeedRecipe.context Src prepare' refines' L.contextSource)
              (SeedRecipe.withNew ρ (fun i => (L.recipe i).mono hprep)) (index' e))
            (fun e => Option.elim (index' e) L.contextGrowthBound
              (fun o => Option.elim o g L.growthBound))
            (fun e => index' e = none) := by
  classical
  intro prepare' refines' hprep hQprep ρ σ hσ hctx
  intro s' index'
  let SourceList := Σ n : ℕ, Fin n → β
  have sourceListApply {X Y : SourceList} (h : X = Y) (x : Fin X.1) :
      X.2 x = Y.2 (Fin.cast (congrArg (fun z : SourceList => z.1) h) x) := by
    cases h
    rfl
  by_cases hpoly : ∃ e, index' e = some none
  · rcases hpoly with ⟨ePoly, hePoly⟩
    intro R' O hPO hplan κ T E E₀ hgood hE₀
    let u : ℕ := s' + (s + 1)
    let posTarget : Fin s' → Fin u := fun e => Fin.castAdd (s + 1) e
    let posInput : Fin s → Fin u := fun e => Fin.natAdd s' e.castSucc
    let posContext : Fin u := Fin.natAdd s' (Fin.last s)
    let j : Fin u → Option ι := Fin.addCases
      (fun e => (index' e).bind id)
      (Fin.lastCases none (fun e => some (index e)))
    let Z : Fin u → FrameAtom C := fun x =>
      Option.elim (j x) (FrameAtom.context C) W
    let Y : Fin s' → FrameAtom C := fun e =>
      Option.elim (index' e) (FrameAtom.context C)
        (fun o => Option.elim o (framePolyAtom A p) W)
    let recipeNew : ∀ e, SeedRecipe Src prepare' refines'
        (Option.elim (index' e) (FrameAtom.context C)
          (fun o => Option.elim o (framePolyAtom A p) W)) := fun e =>
      SeedRecipe.withContext (SeedRecipe.context Src prepare' refines' L.contextSource)
        (SeedRecipe.withNew ρ (fun i => (L.recipe i).mono hprep)) (index' e)
    let recipeAt : ∀ x, SeedRecipe Src prepare refines (Z x) := fun x =>
      SeedRecipe.withContext (SeedRecipe.context Src prepare refines L.contextSource) L.recipe (j x)
    let contextSources : SourceList := ⟨1, fun _ => L.contextSource⟩
    let oldSources : Option ι → SourceList := fun o =>
      ⟨(SeedRecipe.withContext (SeedRecipe.context Src prepare refines L.contextSource)
          L.recipe o).sourceCount,
        (SeedRecipe.withContext (SeedRecipe.context Src prepare refines L.contextSource)
          L.recipe o).source⟩
    let newSources : Option (Option ι) → SourceList := fun o =>
      ⟨(SeedRecipe.withContext (SeedRecipe.context Src prepare' refines' L.contextSource)
          (SeedRecipe.withNew ρ (fun i => (L.recipe i).mono hprep)) o).sourceCount,
        (SeedRecipe.withContext (SeedRecipe.context Src prepare' refines' L.contextSource)
          (SeedRecipe.withNew ρ (fun i => (L.recipe i).mono hprep)) o).source⟩
    let Datum (a : β) (i : κ) :=
      {ev : PacketEvaluation (Src a).core (T.test i) //
        (Src a).Good O (T.test i) ev ∧ ∀ sign j', ev.lift sign j' = (E i).lift sign j'}
    have castDatum {a b' : β} (hab : a = b') {i : κ} (d : Datum a i) : Datum b' i := by
      cases hab
      exact d
    have datumNew (e : Fin s') (x : Fin (recipeNew e).sourceCount) (i : κ) :
        Datum ((recipeNew e).source x) i :=
      ⟨E₀ e x i, hgood e x i, fun sign j' => hE₀ e x i sign j'⟩
    have hSourcesNew (e : Fin s') :
        (⟨(recipeNew e).sourceCount, (recipeNew e).source⟩ : SourceList) = newSources (index' e) := by
      rfl
    have hSourcesPoly (e : Fin s') (he : index' e = some none) :
        (⟨(recipeNew e).sourceCount, (recipeNew e).source⟩ : SourceList) =
          ⟨ρ.sourceCount, ρ.source⟩ := by
      calc
        _ = newSources (index' e) := hSourcesNew e
        _ = ⟨ρ.sourceCount, ρ.source⟩ := by rw [he]; rfl
    have datumPoly (e : Fin s') (he : index' e = some none)
        (x : Fin ρ.sourceCount) (i : κ) : Datum (ρ.source x) i := by
      let hSources := hSourcesPoly e he
      let hcount := congrArg (fun z : SourceList => z.1) hSources
      let x' : Fin (recipeNew e).sourceCount := Fin.cast hcount.symm x
      have hsource := sourceListApply hSources x'
      have hx : Fin.cast hcount x' = x := by simp [x', Fin.cast_cast]
      have hsrc : (recipeNew e).source x' = ρ.source x := by simpa [hx] using hsource
      exact castDatum hsrc (datumNew e x' i)
    have hσDatum (e : Fin s) (y : Fin (L.recipe (index e)).sourceCount) (i : κ) :
        Datum ((L.recipe (index e)).source y) i := by
      exact castDatum (hσ e y) (datumPoly ePoly hePoly (σ (some ⟨e, y⟩)) i)
    have hctxDatum (i : κ) : Datum L.contextSource i :=
      castDatum hctx (datumPoly ePoly hePoly (σ none) i)
    have hjTarget (e : Fin s') : j (posTarget e) = (index' e).bind id := by
      simp [j, posTarget, Fin.addCases_left]
    have hjInput (e : Fin s) : j (posInput e) = some (index e) := by
      simp [j, posInput, Fin.addCases_right, Fin.lastCases_castSucc]
    have hjContext : j posContext = none := by
      change Fin.addCases (fun e => (index' e).bind id)
        (Fin.lastCases none (fun e => some (index e))) (Fin.natAdd s' (Fin.last s)) = none
      rw [Fin.addCases_right, Fin.lastCases_last]
    have hOldSourcesAt (x : Fin u) :
        (⟨(recipeAt x).sourceCount, (recipeAt x).source⟩ : SourceList) = oldSources (j x) := rfl
    have hSourcesTarget (e : Fin s') (hne : index' e ≠ some none) :
        (⟨(recipeAt (posTarget e)).sourceCount, (recipeAt (posTarget e)).source⟩ : SourceList) =
          ⟨(recipeNew e).sourceCount, (recipeNew e).source⟩ := by
      calc
        _ = oldSources (j (posTarget e)) := hOldSourcesAt (posTarget e)
        _ = oldSources ((index' e).bind id) := congrArg oldSources (hjTarget e)
        _ = newSources (index' e) := by
          cases he : index' e with
          | none => rfl
          | some o =>
            cases o with
            | none => exact False.elim (hne he)
            | some i => rfl
        _ = ⟨(recipeNew e).sourceCount, (recipeNew e).source⟩ := (hSourcesNew e).symm
    have hSourcesTargetContext (e : Fin s') (he : index' e = some none) :
        (⟨(recipeAt (posTarget e)).sourceCount, (recipeAt (posTarget e)).source⟩ : SourceList) =
          ⟨1, fun _ => L.contextSource⟩ := by
      calc
        _ = oldSources (j (posTarget e)) := hOldSourcesAt (posTarget e)
        _ = oldSources none := by rw [hjTarget e, he]; rfl
        _ = contextSources := by rfl
        _ = ⟨1, fun _ => L.contextSource⟩ := rfl
    have hSourcesInput (e : Fin s) :
        (⟨(recipeAt (posInput e)).sourceCount, (recipeAt (posInput e)).source⟩ : SourceList) =
          ⟨(L.recipe (index e)).sourceCount, (L.recipe (index e)).source⟩ := by
      calc
        _ = oldSources (j (posInput e)) := hOldSourcesAt (posInput e)
        _ = oldSources (some (index e)) := by rw [hjInput e]
        _ = ⟨(L.recipe (index e)).sourceCount, (L.recipe (index e)).source⟩ := by
          rfl
    have hSourcesContext :
        (⟨(recipeAt posContext).sourceCount, (recipeAt posContext).source⟩ : SourceList) =
          ⟨1, fun _ => L.contextSource⟩ := by
      calc
        _ = oldSources (j posContext) := hOldSourcesAt posContext
        _ = oldSources none := by rw [hjContext]
        _ = contextSources := by rfl
        _ = ⟨1, fun _ => L.contextSource⟩ := rfl
    have hTargetDatum (e : Fin s') (hne : index' e ≠ some none)
        (y : Fin (recipeAt (posTarget e)).sourceCount) (i : κ) :
        Datum ((recipeAt (posTarget e)).source y) i := by
      let hSources := hSourcesTarget e hne
      let hcount := congrArg (fun z : SourceList => z.1) hSources
      let y' : Fin (recipeNew e).sourceCount := Fin.cast hcount y
      have hsrc := sourceListApply hSources y
      exact castDatum hsrc.symm (datumNew e y' i)
    have hTargetContextDatum (e : Fin s') (he : index' e = some none)
        (y : Fin (recipeAt (posTarget e)).sourceCount) (i : κ) :
        Datum ((recipeAt (posTarget e)).source y) i := by
      have hsrc := sourceListApply (hSourcesTargetContext e he) y
      have hsrc' : (recipeAt (posTarget e)).source y = L.contextSource := by
        simpa using hsrc
      exact castDatum hsrc'.symm (hctxDatum i)
    have hInputDatum (e : Fin s) (y : Fin (recipeAt (posInput e)).sourceCount) (i : κ) :
        Datum ((recipeAt (posInput e)).source y) i := by
      let hSources := hSourcesInput e
      let hcount := congrArg (fun z : SourceList => z.1) hSources
      let y' : Fin (L.recipe (index e)).sourceCount := Fin.cast hcount y
      have hsrc := sourceListApply hSources y
      exact castDatum hsrc.symm (hσDatum e y' i)
    have hContextDatum (y : Fin (recipeAt posContext).sourceCount) (i : κ) :
        Datum ((recipeAt posContext).source y) i := by
      have hsrc := sourceListApply hSourcesContext y
      have hsrc' : (recipeAt posContext).source y = L.contextSource := by
        simpa using hsrc
      exact castDatum hsrc'.symm (hctxDatum i)
    have dataExt : ∀ x y i, Datum ((recipeAt x).source y) i := by
      intro x
      refine Fin.addCases
        (motive := fun x => ∀ y : Fin (recipeAt x).sourceCount, ∀ i, Datum ((recipeAt x).source y) i)
        ?_ ?_ x
      · intro e
        cases he : index' e with
        | none =>
          intro y i
          exact hTargetDatum e (by simp [he]) y i
        | some o =>
          cases o with
          | none =>
            intro y i
            exact hTargetContextDatum e he y i
          | some j' =>
            intro y i
            exact hTargetDatum e (by simp [he]) y i
      · intro z
        refine Fin.lastCases
          (motive := fun z => ∀ y : Fin (recipeAt (Fin.natAdd s' z)).sourceCount,
            ∀ i, Datum ((recipeAt (Fin.natAdd s' z)).source y) i)
          ?_ ?_ z
        · intro y i
          exact hContextDatum y i
        · intro e y i
          exact hInputDatum e y i
    let E₀' : ∀ x y i, PacketEvaluation (Src ((recipeAt x).source y)).core (T.test i) :=
      fun x y i => (dataExt x y i).val
    have hgood' : ∀ x y i, (Src ((recipeAt x).source y)).Good O (T.test i) (E₀' x y i) :=
      fun x y i => (dataExt x y i).property.1
    have hE₀' : ∀ x y i sign j', (E₀' x y i).lift sign j' = (E i).lift sign j' :=
      fun x y i sign j' => (dataExt x y i).property.2 sign j'
    let hX : (Q R').Refines O := (refines (Q R')).trans ((hQprep R').trans hPO)
    let hR : R'.Refines O := (refines' R').trans hPO
    let seedBase : ∀ x i, PacketEvaluation (Z x).core
        ((T.weaken (PacketRequest.frameOverlay_refines_right hX) rfl).test i) :=
      fun x i => (recipeAt x).target (Q R') O ((hQprep R').trans hPO)
        (T.test i) (E i) (fun y => E₀' x y i) (fun y => hE₀' x y i)
    let seedNew : ∀ e i, PacketEvaluation (Y e).core
        ((T.weaken (PacketRequest.frameOverlay_refines_right hR) rfl).test i) :=
      fun e i => (recipeNew e).target R' O hPO (T.test i) (E i)
        (fun y => E₀ e y i) (fun y => hE₀ e y i)
    have hSeedLift : ∀ x i sign j', (seedBase x i).lift sign j' = (E i).lift sign j' := by
      intro x i sign j'
      exact (recipeAt x).target_lifts (Q R') O ((hQprep R').trans hPO)
        (T.test i) (E i) (fun y => E₀' x y i) (fun y => hE₀' x y i) sign j'
    have hTargetLift : ∀ e i sign j', (seedNew e i).lift sign j' = (E i).lift sign j' := by
      intro e i sign j'
      exact (recipeNew e).target_lifts R' O hPO (T.test i) (E i)
        (fun y => E₀ e y i) (fun y => hE₀ e y i) sign j'
    have hTargetJointLift : ∀ e i sign j', (seedNew e i).lift sign j' =
        (seedBase posContext i).lift sign j' := by
      intro e i sign j'
      rw [hTargetLift e i sign j', hSeedLift posContext i sign j']
    have hInputCore : ∀ e, (Z (posInput e)).core = A.core e := by
      intro e
      change (Option.elim (j (posInput e)) (FrameAtom.context C) W).core = A.core e
      rw [hjInput e]
      exact hindex e
    have hContextCore : (Z posContext).core = C := by
      change (Option.elim (j posContext) (FrameAtom.context C) W).core = C
      rw [hjContext]
      rfl
    obtain ⟨B, hB, hBkeep⟩ := L.estimates u j (Q R') O ((hQprep R').trans hPO) hplan κ T E
      E₀' hgood' hE₀'
    have hBGrowth : ∀ e, B.growthBound (posInput e) = L.growthBound (index e) := by
      intro e
      calc
        B.growthBound (posInput e) = Option.elim (j (posInput e)) L.contextGrowthBound L.growthBound := hB _
        _ = L.growthBound (index e) := by rw [hjInput e]; rfl
    have hAllLift : ∀ x i sign j', (seedBase x i).lift sign j' =
        (seedBase posContext i).lift sign j' := by
      intro x i sign j'
      rw [hSeedLift x i sign j', hSeedLift posContext i sign j']
    let pick : Fin s' → Option (Fin u) := fun e =>
      if index' e = some none then none else some (posTarget e)
    have hPick : ∀ e x, pick e = some x → Y e = Z x := by
      intro e x hpick
      by_cases hePoly : index' e = some none
      · simp [pick, hePoly] at hpick
      · have hx : x = posTarget e := by
          have hEq : some (posTarget e) = some x := by simpa [pick, hePoly] using hpick
          exact (Option.some.inj hEq).symm
        subst x
        cases he : index' e with
        | none => simp [Y, Z, j, posTarget, he]
        | some o =>
          cases o with
          | none => exact False.elim (hePoly he)
          | some i => simp [Y, Z, j, posTarget, he]
    have hNone : ∀ e, pick e = none → Y e = framePolyAtom A p := by
      intro e hpick
      by_cases hePoly : index' e = some none
      · simpa [Y, hePoly]
      · have hFalse : some (posTarget e) = none := by simpa [pick, hePoly] using hpick
        cases hFalse
    have hB0 : B.growthBound posContext = L.contextGrowthBound := by
      have h := hB posContext
      simp only [hjContext] at h
      exact h
    obtain ⟨B', hPickGrowth, hPolyGrowth, -, -, hPickHEq⟩ :=
      hJoint R' O hX hR T Z seedBase B posContext hContextCore posInput hInputCore hAllLift
        hBGrowth hB0 Y pick seedNew hPick hNone hTargetJointLift
    refine ⟨B', ?_, ?_⟩
    · intro e
      by_cases hePoly' : index' e = some none
      · simpa [hePoly'] using hPolyGrowth e (by simp [pick, hePoly'])
      · have hpick : pick e = some (posTarget e) := by simp [pick, hePoly']
        calc
          B'.growthBound e = B.growthBound (posTarget e) := hPickGrowth e (posTarget e) hpick
          _ = Option.elim (j (posTarget e)) L.contextGrowthBound L.growthBound := hB (posTarget e)
          _ = Option.elim (index' e) L.contextGrowthBound
              (fun o => Option.elim o g L.growthBound) := by
                rw [hjTarget e]
                cases he : index' e with
                | none => simp [he]
                | some o =>
                  cases o with
                  | none => exact False.elim (hePoly' he)
                  | some i => simp [he]
    · intro e he i c
      have he' : index' e = none := he
      have hne : index' e ≠ some none := by simp [he']
      have hpick : pick e = some (posTarget e) := by simp [pick, hne]
      have hjNone : j (posTarget e) = none := by simp [hjTarget e, he']
      exact ctx_keep_cutoff _ _ _ _ _ he' hjNone _ _ _ _ _ _ _ _ _ _
        (hPickHEq e (posTarget e) hpick i) (hBkeep (posTarget e) hjNone i) c
  · intro R' O hPO hplan κ T E E₀ hgood hE₀
    let j : Fin s' → Option ι := fun e => (index' e).bind id
    let Y : Fin s' → FrameAtom C := fun e =>
      Option.elim (index' e) (FrameAtom.context C)
        (fun o => Option.elim o (framePolyAtom A p) W)
    let Z : Fin s' → FrameAtom C := fun e =>
      Option.elim (j e) (FrameAtom.context C) W
    let recipeNew : ∀ e, SeedRecipe Src prepare' refines'
        (Option.elim (index' e) (FrameAtom.context C)
          (fun o => Option.elim o (framePolyAtom A p) W)) := fun e =>
      SeedRecipe.withContext (SeedRecipe.context Src prepare' refines' L.contextSource)
        (SeedRecipe.withNew ρ (fun i => (L.recipe i).mono hprep)) (index' e)
    let recipeOld : ∀ e, SeedRecipe Src prepare refines (Z e) := fun e =>
      SeedRecipe.withContext (SeedRecipe.context Src prepare refines L.contextSource) L.recipe (j e)
    let oldSources : Option ι → SourceList := fun o =>
      ⟨(SeedRecipe.withContext (SeedRecipe.context Src prepare refines L.contextSource)
          L.recipe o).sourceCount,
        (SeedRecipe.withContext (SeedRecipe.context Src prepare refines L.contextSource)
          L.recipe o).source⟩
    let newSources : Option (Option ι) → SourceList := fun o =>
      ⟨(SeedRecipe.withContext (SeedRecipe.context Src prepare' refines' L.contextSource)
          (SeedRecipe.withNew ρ (fun i => (L.recipe i).mono hprep)) o).sourceCount,
        (SeedRecipe.withContext (SeedRecipe.context Src prepare' refines' L.contextSource)
          (SeedRecipe.withNew ρ (fun i => (L.recipe i).mono hprep)) o).source⟩
    have hY : ∀ e, Y e = Z e := by
      intro e
      dsimp [Y, Z, j]
      cases he : index' e with
      | none => rfl
      | some o =>
        cases o with
        | none => exact False.elim (hpoly ⟨e, he⟩)
        | some i => rfl
    let Datum (a : β) (i : κ) :=
      {ev : PacketEvaluation (Src a).core (T.test i) //
        (Src a).Good O (T.test i) ev ∧ ∀ sign j', ev.lift sign j' = (E i).lift sign j'}
    have castDatum {a b' : β} (hab : a = b') {i : κ} (d : Datum a i) : Datum b' i := by
      cases hab
      exact d
    have datumNew (e : Fin s') (x : Fin (recipeNew e).sourceCount) (i : κ) :
        Datum ((recipeNew e).source x) i :=
      ⟨E₀ e x i, hgood e x i, fun sign j' => hE₀ e x i sign j'⟩
    have hSourcesNew (e : Fin s') :
        (⟨(recipeNew e).sourceCount, (recipeNew e).source⟩ : SourceList) = newSources (index' e) := rfl
    have hSourcesNoPoly (e : Fin s') :
        (⟨(recipeOld e).sourceCount, (recipeOld e).source⟩ : SourceList) =
          ⟨(recipeNew e).sourceCount, (recipeNew e).source⟩ := by
      calc
        _ = oldSources (j e) := rfl
        _ = oldSources ((index' e).bind id) := rfl
        _ = newSources (index' e) := by
          cases he : index' e with
          | none => rfl
          | some o =>
            cases o with
            | none => exact False.elim (hpoly ⟨e, he⟩)
            | some i => rfl
        _ = ⟨(recipeNew e).sourceCount, (recipeNew e).source⟩ := (hSourcesNew e).symm
    let oldDatum : ∀ e x i, Datum ((recipeOld e).source x) i := fun e x i =>
      let hSources := hSourcesNoPoly e
      let hcount := congrArg (fun z : SourceList => z.1) hSources
      let x' : Fin (recipeNew e).sourceCount := Fin.cast hcount x
      let hsrc := sourceListApply hSources x
      castDatum hsrc.symm (datumNew e x' i)
    let E₀old : ∀ e x i, PacketEvaluation (Src ((recipeOld e).source x)).core (T.test i) :=
      fun e x i => (oldDatum e x i).val
    have hgoodOld : ∀ e x i,
        (Src ((recipeOld e).source x)).Good O (T.test i) (E₀old e x i) :=
      fun e x i => (oldDatum e x i).property.1
    have hliftOld : ∀ e x i sign j', (E₀old e x i).lift sign j' = (E i).lift sign j' :=
      fun e x i sign j' => (oldDatum e x i).property.2 sign j'
    let seedNew : ∀ e i, PacketEvaluation (Y e).core
        ((T.weaken (PacketRequest.frameOverlay_refines_right ((refines' R').trans hPO)) rfl).test i) :=
      fun e i => (recipeNew e).target R' O hPO (T.test i) (E i)
        (fun x => E₀ e x i) (fun x => hE₀ e x i)
    let seedOld : ∀ e i, PacketEvaluation (Z e).core
        ((T.weaken (PacketRequest.frameOverlay_refines_right
          ((refines R').trans ((hprep R').trans hPO))) rfl).test i) :=
      fun e i => (recipeOld e).target R' O ((hprep R').trans hPO) (T.test i) (E i)
        (fun x => E₀old e x i) (fun x => hliftOld e x i)
    have hseedNewLift : ∀ e i sign j', (seedNew e i).lift sign j' = (E i).lift sign j' := by
      intro e i sign j'
      exact (recipeNew e).target_lifts R' O hPO (T.test i) (E i)
        (fun x => E₀ e x i) (fun x => hE₀ e x i) sign j'
    have hseedOldLift : ∀ e i sign j', (seedOld e i).lift sign j' = (E i).lift sign j' := by
      intro e i sign j'
      exact (recipeOld e).target_lifts R' O ((hprep R').trans hPO) (T.test i) (E i)
        (fun x => E₀old e x i) (fun x => hliftOld e x i) sign j'
    have hseedLift : ∀ e i sign j', (seedNew e i).lift sign j' = (seedOld e i).lift sign j' := by
      intro e i sign j'
      rw [hseedNewLift, hseedOldLift]
    have hbound : ∀ e,
        Option.elim (j e) L.contextGrowthBound L.growthBound =
          Option.elim (index' e) L.contextGrowthBound
            (fun o => Option.elim o g L.growthBound) := by
      intro e
      dsimp [j]
      cases he : index' e with
      | none => rfl
      | some o =>
        cases o with
        | none => exact False.elim (hpoly ⟨e, he⟩)
        | some i => rfl
    obtain ⟨B, hB, hBkeep⟩ := L.estimates s' j R' O ((hprep R').trans hPO) hplan κ T E
      E₀old hgoodOld hliftOld
    obtain ⟨B', htrans, hTrHEq⟩ :=
      FrameEstimates.transport B Y (fun e => e) hY seedNew hseedLift
    refine ⟨B', ?_, ?_⟩
    · intro e
      calc
        B'.growthBound e = B.growthBound e := htrans e
        _ = Option.elim (j e) L.contextGrowthBound L.growthBound := hB e
        _ = Option.elim (index' e) L.contextGrowthBound
            (fun o => Option.elim o g L.growthBound) := hbound e
    · intro e he i c
      have he' : index' e = none := he
      have hjNone : j e = none := by simp [j, he']
      exact ctx_keep_cutoff _ _ _ _ _ he' hjNone _ _ _ _ _ _ _ _ _ _
        (hTrHEq e i) (hBkeep e hjNone i) c


/-- **Joint estimates with a frame polynomial.** There is a request `Q R` refining the polynomial's source request at
every `R` such that, at every preparation containing the library's and the library's preparation of `Q`, for every
recipe of the polynomial core whose sources are its inputs' sources and the context's, the library extended by the
polynomial has joint
estimates for every finite tuple of its packets and the context, at a growth constant of the polynomial depending only
on the request. Source: 03-separation.tex:93–103,149–204; 04-calculus.tex:95–127,245–313,407–429. -/
theorem framePolyEstimates_exists {C : PacketCore Tag F n b} (D : PacketData C)
    {β : Type} (Src : β → SeededFrameAtom C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
    (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
    (p : PacketPolynomial s) :
    ∃ Q : PacketRequest m n k b → PacketRequest m n k b,
      (∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines (Q R)) ∧
      (∀ R, (Q R).SameJoinControls R) ∧
      ∀ (prepare' : PacketRequest m n k b → PacketRequest m n k b)
        (refines' : ∀ R : PacketRequest m n k b, R.Refines (prepare' R))
        (hprep : ∀ R, (prepare R).Refines (prepare' R))
        (hQprep : ∀ R, (prepare (Q R)).Refines (prepare' R))
        (ρ : SeedRecipe Src prepare' refines' (framePolyAtom A p))
        (σ : Option (Σ e : Fin s, Fin (L.recipe (index e)).sourceCount) ≃ Fin ρ.sourceCount),
        (∀ e y, ρ.source (σ (some ⟨e, y⟩)) = (L.recipe (index e)).source y) →
        ρ.source (σ none) = L.contextSource →
        ∃ g : PacketRequest m n k b → ℝ,
          (∀ R R' : PacketRequest m n k b, R.SameGrowthShape R' → g R = g R') ∧
          ∀ (s' : ℕ) (index' : Fin s' → Option (Option ι)),
          RecipeOverlayFrameEstimates D Src prepare' refines' s'
            (fun e => Option.elim (index' e) (FrameAtom.context C)
              (fun o => Option.elim o (framePolyAtom A p) W))
            (fun e => SeedRecipe.withContext
              (SeedRecipe.context Src prepare' refines' L.contextSource)
              (SeedRecipe.withNew ρ (fun i => (L.recipe i).mono hprep)) (index' e))
            (fun e => Option.elim (index' e) L.contextGrowthBound
              (fun o => Option.elim o g L.growthBound))
            (fun e => index' e = none) := by
  classical
  obtain ⟨Q, g, hginv, hQ, hQjoin, hJoint⟩ :=
    framePolyJoint_exists A p (fun e => L.growthBound (index e))
      (fun e => L.growthBound_sameShape (index e)) L.contextGrowthBound L.contextGrowthBound_sameShape
  refine ⟨Q, hQ, hQjoin, ?_⟩
  intro prepare' refines' hprep hQprep ρ σ hσ hctx
  exact ⟨g, hginv, framePolyEstimates_of_productRule D Src prepare refines W L
    A index hindex p Q g hQ hJoint prepare' refines' hprep hQprep ρ σ hσ hctx⟩

end Hilbert16.FramePolynomial
