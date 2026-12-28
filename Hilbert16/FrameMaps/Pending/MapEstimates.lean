import Hilbert16.Blueprint.FlagCalculus.FrameGrowthControl
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context2
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.FramePackage.RecipeOverlayFrameEstimates
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeedRecipe
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.FramePackage.WithContext
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.FrameMaps.Pending.MapJoint
import Hilbert16.FrameMaps.Pending.MapMember
import Hilbert16.FramePolynomial.Pending.FrameEstimatesTransport
import Hilbert16.FramePolynomial.Recipes
/-! # Joint estimates of a library extended by a map

Source: 03-separation.tex:93–103,149–204; 04-calculus.tex:95–127,245–313,407–429.
-/

noncomputable section

namespace Hilbert16.FrameMaps

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The context's recipe, with the library's recipes added, at the index `o = none` is the context's own
recipe: its result is the given context evaluation weakened to the overlay, so its cutoff tags are those of
the evaluation. -/
private theorem withContext_context_cut {C : PacketCore Tag F n b} {β : Type}
    {Src : β → SeededFrameAtom C}
    {prepare : PacketRequest m n k b → PacketRequest m n k b}
    {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)} (x : β)
    {ι : Type} {W : ι → FrameAtom C} (ρ : ∀ i, SeedRecipe Src prepare refines (W i))
    (o : Option ι) (ho : o = none) (R' O : PacketRequest m n k b) (hPO : (prepare R').Refines O)
    (T : PacketTest F n b O) (E : PacketEvaluation C T)
    (Es : ∀ y : Fin (SeedRecipe.withContext (SeedRecipe.context Src prepare refines x) ρ o).sourceCount,
      PacketEvaluation (Src ((SeedRecipe.withContext
        (SeedRecipe.context Src prepare refines x) ρ o).source y)).core T)
    (hEs : ∀ y sign j, (Es y).lift sign j = E.lift sign j) :
    HEq (fun c => (((SeedRecipe.withContext (SeedRecipe.context Src prepare refines x) ρ o).target
      R' O hPO T E Es hEs).cutoff c).lift) (fun c => (E.cutoff c).lift) := by
  subst ho
  exact HEq.rfl

/-- The map rule for joint frame estimates, with the cutoff branches of the picked members: the statement of
`frameMapJoint_exists` with its cutoff clause proved here. -/
private theorem frameMapJoint_cutoffs {C P : PacketCore Tag F n b} (Y : FrameAtom C)
    (M : PreparedPacketEvaluationMap P Y.core) (hM : PreparedScaleLossTransport M)
    (hMinv : M.GrowthControlInvariant) (G : PacketRequest m n k b → ℝ)
    (hG : ∀ L L' : PacketRequest m n k b, L.SameGrowthShape L' → G L = G L')
    (R O : PacketRequest m n k b) (hR₁ : (M.prepare (M.raised G R)).Refines O)
    (hR : R.Refines O) {κ : Type} (T₀ : ControlledPacketTests F b O κ) {u : ℕ}
    (Z : Fin u → FrameAtom C)
    (seed : ∀ x i, PacketEvaluation (Z x).core
      ((T₀.weaken (PacketRequest.frameOverlay_refines_right hR₁) rfl).test i))
    (B : FrameEstimates (T₀.weaken (PacketRequest.frameOverlay_refines_right hR₁) rfl) u Z seed
      (fun _ _ _ _ => True))
    (c₀ : Fin u) (hc₀ : (Z c₀).core = P) (hGc : B.growthBound c₀ = G)
    {t : ℕ} (Yt : Fin t → FrameAtom C) (pick : Fin t → Option (Fin u))
    (seed' : ∀ e i, PacketEvaluation (Yt e).core
      ((T₀.weaken (PacketRequest.frameOverlay_refines_right hR) rfl).test i))
    (hpick : ∀ e x, pick e = some x → Yt e = Z x) (hnew : ∀ e, pick e = none → Yt e = Y)
    (hlift : ∀ e i sign j, (seed' e i).lift sign j =
      (seed (Option.elim (pick e) c₀ id) i).lift sign j) :
    ∃ B' : FrameEstimates (T₀.weaken (PacketRequest.frameOverlay_refines_right hR) rfl) t Yt seed'
        (fun _ _ _ _ => True),
      (∀ e x, pick e = some x → B'.growthBound e = B.growthBound x) ∧
        (∀ e, pick e = none → B'.growthBound e = fun L => M.growthTransport L (G (M.prepare L))) ∧
        ∀ e x, pick e = some x → ∀ i, HEq (fun c => ((B'.evaluation e i).cutoff c).lift)
          (fun c => ((B.evaluation x i).cutoff c).lift) := by
  subst hc₀
  have hRR : R.Refines (M.prepare (M.raised G R)) :=
    (mjRefines_raise R _).trans (M.refines _)
  obtain ⟨E', Bn, hlifts, hgN, hout, hc⟩ := mapOverlayMember_exists M hM hMinv G hG R O hR₁ hR T₀
    (fun i => B.evaluation c₀ i) (B.bounds c₀)
    (fun L hL => by
      have h := B.growth c₀ L hL
      rw [congrFun hGc L] at h
      exact h)
  have hY : ∀ e, Yt e = (Fin.cons Y Z : Fin (u + 1) → FrameAtom C) (mjPick pick e) := by
    intro e
    unfold mjPick
    cases h : pick e with
    | none => exact hnew e h
    | some x => exact hpick e x h
  have hlift' : ∀ e i sign j, (seed' e i).lift sign j =
      (mjLift hR₁ hRR hR T₀ Z Y E' seed (mjPick pick e) i).lift sign j := by
    intro e i sign j
    have e1 := hlift e i sign j
    unfold mjPick
    cases h : pick e with
    | none =>
      rw [h] at e1
      show (seed' e i).lift sign j = (E' i).lift sign j
      rw [hlifts i sign j, B.same_lifts c₀ i sign j]
      exact e1
    | some x =>
      rw [h] at e1
      exact e1
  obtain ⟨B', hB'⟩ := FrameEstimates.transport
    (mjPool hR₁ hRR hR T₀ B c₀ E' (fun L => M.growthTransport L (G (M.prepare L))) Bn hgN hout hc)
    Yt (mjPick pick) hY seed' hlift'
  refine ⟨B', ?_, ?_, ?_⟩
  · intro e x hx
    rw [hB'.1 e]
    unfold mjPick
    rw [hx]
    rfl
  · intro e hx
    rw [hB'.1 e]
    unfold mjPick
    rw [hx]
    rfl
  · intro e x hx i
    have hw : mjPick pick e = Fin.succ x := by
      unfold mjPick
      rw [hx]
      rfl
    have key : ∀ (w : Fin (u + 1)), w = Fin.succ x → HEq
        (fun c => ((mjLift hR₁ hRR hR T₀ Z Y E' (fun y i' => B.evaluation y i') w i).cutoff c).lift)
        (fun c => ((B.evaluation x i).cutoff c).lift) := by
      intro w hw'
      subst hw'
      exact HEq.rfl
    exact (hB'.2 e i).trans (key _ hw)

/-- **Joint estimates with a map.** Let `M` be a full map with the factor-transport sidecar from the core of a
library packet or of the context (`j₀`) to a frame packet `Y`, with growth constant and preparation reading only the
shape of a request, over a library whose growth constants do too. At every preparation containing the library's and
the library's preparation of the map's preparation of each raised request, for every recipe of `Y` with the source's
sources, the library extended by `Y` has joint estimates for every finite tuple of its packets and the context, with
growth constant `M.growthTransport R (G (M.prepare R))` for `Y`, `G` the source's.
Source: 03-separation.tex:93–103,149–204; 04-calculus.tex:95–127,245–313,407–429. -/
theorem frameMapEstimates_exists {C : PacketCore Tag F n b} (D : PacketData C)
    {β : Type} (Src : β → SeededFrameAtom C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
    (j₀ : Option ι) {P : PacketCore Tag F n b}
    (hj₀ : (Option.elim j₀ (FrameAtom.context C) W).core = P) (Y : FrameAtom C)
    (M : PreparedPacketEvaluationMap P Y.core) (hM : PreparedScaleLossTransport M)
    (hMinv : M.GrowthControlInvariant) (hLinv : L.GrowthControlInvariant)
    (prepare' : PacketRequest m n k b → PacketRequest m n k b)
    (refines' : ∀ R : PacketRequest m n k b, R.Refines (prepare' R))
    (hprep : ∀ R, (prepare R).Refines (prepare' R))
    (hsrc : ∀ R, (prepare (M.prepare
      (M.raised (Option.elim j₀ L.contextGrowthBound L.growthBound) R))).Refines (prepare' R))
    (ρ : SeedRecipe Src prepare' refines' Y)
    (σ : Fin (SeedRecipe.withContext (SeedRecipe.context Src prepare refines L.contextSource)
      L.recipe j₀).sourceCount ≃ Fin ρ.sourceCount)
    (hσ : ∀ y, ρ.source (σ y) = (SeedRecipe.withContext
      (SeedRecipe.context Src prepare refines L.contextSource) L.recipe j₀).source y) :
    ∀ (s' : ℕ) (index' : Fin s' → Option (Option ι)),
      RecipeOverlayFrameEstimates D Src prepare' refines' s'
        (fun e => Option.elim (index' e) (FrameAtom.context C) (fun o => Option.elim o Y W))
        (fun e => SeedRecipe.withContext (SeedRecipe.context Src prepare' refines' L.contextSource)
          (SeedRecipe.withNew ρ (fun i => (L.recipe i).mono hprep)) (index' e))
        (fun e => Option.elim (index' e) L.contextGrowthBound
          (fun o => Option.elim o
            (fun R => M.growthTransport R
              (Option.elim j₀ L.contextGrowthBound L.growthBound (M.prepare R)))
            L.growthBound))
        (fun e => index' e = none) := by
  classical
  intro s' index'
  let SourceList := Σ n : ℕ, Fin n → β
  have sourceListApply {X X' : SourceList} (h : X = X') (x : Fin X.1) :
      X.2 x = X'.2 (Fin.cast (congrArg (fun z : SourceList => z.1) h) x) := by
    cases h
    rfl
  by_cases hpoly : ∃ e, index' e = some none
  · obtain ⟨eY, heY⟩ := hpoly
    intro R' O hPO hplan κ A E E₀ hgood hE₀
    -- library index of a statement member; the expanded tuple has the members `castSucc e` and `last`
    let g' : Option (Option ι) → Option ι := fun o =>
      Option.elim o none (fun o' => Option.elim o' j₀ some)
    let jT : Fin (s' + 1) → Option ι :=
      Fin.lastCases (motive := fun _ => Option ι) j₀ (fun e => g' (index' e))
    let Zt : Fin (s' + 1) → FrameAtom C := fun x => Option.elim (jT x) (FrameAtom.context C) W
    let Yst : Fin s' → FrameAtom C := fun e =>
      Option.elim (index' e) (FrameAtom.context C) (fun o => Option.elim o Y W)
    let ρst : ∀ e, SeedRecipe Src prepare' refines' (Yst e) := fun e =>
      SeedRecipe.withContext (SeedRecipe.context Src prepare' refines' L.contextSource)
        (SeedRecipe.withNew ρ (fun i => (L.recipe i).mono hprep)) (index' e)
    let recipeT : ∀ x, SeedRecipe Src prepare refines (Zt x) := fun x =>
      SeedRecipe.withContext (SeedRecipe.context Src prepare refines L.contextSource) L.recipe (jT x)
    let srcSt : Option (Option ι) → SourceList := fun o =>
      ⟨(SeedRecipe.withContext (SeedRecipe.context Src prepare' refines' L.contextSource)
          (SeedRecipe.withNew ρ (fun i => (L.recipe i).mono hprep)) o).sourceCount,
        (SeedRecipe.withContext (SeedRecipe.context Src prepare' refines' L.contextSource)
          (SeedRecipe.withNew ρ (fun i => (L.recipe i).mono hprep)) o).source⟩
    let srcL : Option ι → SourceList := fun o =>
      ⟨(SeedRecipe.withContext (SeedRecipe.context Src prepare refines L.contextSource)
          L.recipe o).sourceCount,
        (SeedRecipe.withContext (SeedRecipe.context Src prepare refines L.contextSource)
          L.recipe o).source⟩
    have hsrcEq' : ∀ o : Option (Option ι), o ≠ some none → srcL (g' o) = srcSt o := by
      intro o ho
      cases o with
      | none => rfl
      | some o' =>
        cases o' with
        | none => exact absurd rfl ho
        | some i => rfl
    have hjlast : jT (Fin.last s') = j₀ := by simp [jT]
    have hjc : ∀ e : Fin s', jT (Fin.castSucc e) = g' (index' e) := fun e => by simp [jT]
    -- the seed data of the statement's members and of the map's source
    let Datum (a : β) (i : κ) : Type :=
      {ev : PacketEvaluation (Src a).core (A.test i) //
        (Src a).Good O (A.test i) ev ∧ ∀ sign j', ev.lift sign j' = (E i).lift sign j'}
    have castDatum {a a' : β} (h : a = a') {i : κ} (d : Datum a i) : Datum a' i := by
      cases h
      exact d
    have datumSt (e : Fin s') (x : Fin (ρst e).sourceCount) (i : κ) :
        Datum ((ρst e).source x) i :=
      ⟨E₀ e x i, hgood e x i, fun sign j' => hE₀ e x i sign j'⟩
    have castSrc {o1 o2 : Option ι} (h : o1 = o2)
        (y : Fin (SeedRecipe.withContext (SeedRecipe.context Src prepare refines L.contextSource)
          L.recipe o1).sourceCount) (i : κ)
        (d : ∀ (y' : Fin (SeedRecipe.withContext (SeedRecipe.context Src prepare refines
          L.contextSource) L.recipe o2).sourceCount) (i' : κ),
          Datum ((SeedRecipe.withContext (SeedRecipe.context Src prepare refines L.contextSource)
            L.recipe o2).source y') i') :
        Datum ((SeedRecipe.withContext (SeedRecipe.context Src prepare refines L.contextSource)
          L.recipe o1).source y) i := by
      subst h
      exact d y i
    -- the sources of the map's source recipe: the member `eY` has them, with the context index
    have hEqY : (⟨(ρst eY).sourceCount, (ρst eY).source⟩ : SourceList) =
        ⟨ρ.sourceCount, ρ.source⟩ :=
      congrArg srcSt heY
    have datumRho (y : Fin ρ.sourceCount) (i : κ) : Datum (ρ.source y) i := by
      have hcount := congrArg (fun z : SourceList => z.1) hEqY
      let y' : Fin (ρst eY).sourceCount := Fin.cast hcount.symm y
      have hsource := sourceListApply hEqY y'
      have hy : Fin.cast hcount y' = y := by simp [y', Fin.cast_cast]
      have hsrc' : (ρst eY).source y' = ρ.source y := by simpa [hy] using hsource
      exact castDatum hsrc' (datumSt eY y' i)
    have datumJ0 (y : Fin (SeedRecipe.withContext (SeedRecipe.context Src prepare refines
        L.contextSource) L.recipe j₀).sourceCount) (i : κ) :
        Datum ((SeedRecipe.withContext (SeedRecipe.context Src prepare refines L.contextSource)
          L.recipe j₀).source y) i :=
      castDatum (hσ y) (datumRho (σ y) i)
    have datumNonY (e : Fin s') (hye : index' e ≠ some none)
        (y : Fin (recipeT (Fin.castSucc e)).sourceCount) (i : κ) :
        Datum ((recipeT (Fin.castSucc e)).source y) i := by
      have hEqT : (⟨(recipeT (Fin.castSucc e)).sourceCount, (recipeT (Fin.castSucc e)).source⟩ :
          SourceList) = ⟨(ρst e).sourceCount, (ρst e).source⟩ :=
        (congrArg srcL (hjc e)).trans (hsrcEq' (index' e) hye)
      have hcount := congrArg (fun z : SourceList => z.1) hEqT
      have hs := sourceListApply hEqT y
      exact castDatum hs.symm (datumSt e (Fin.cast hcount y) i)
    have datumT : ∀ (x : Fin (s' + 1)) (y : Fin (recipeT x).sourceCount) (i : κ),
        Datum ((recipeT x).source y) i := by
      intro x
      refine Fin.lastCases
        (motive := fun x => ∀ (y : Fin (recipeT x).sourceCount) (i : κ),
          Datum ((recipeT x).source y) i) ?_ ?_ x
      · intro y i
        exact castSrc hjlast y i datumJ0
      · intro e y i
        by_cases hye : index' e = some none
        · have hjE : jT (Fin.castSucc e) = j₀ := by rw [hjc e, hye]; rfl
          exact castSrc hjE y i datumJ0
        · exact datumNonY e hye y i
    let E₀T : ∀ x y i, PacketEvaluation (Src ((recipeT x).source y)).core (A.test i) :=
      fun x y i => (datumT x y i).val
    have hgoodT : ∀ x y i, (Src ((recipeT x).source y)).Good O (A.test i) (E₀T x y i) :=
      fun x y i => (datumT x y i).property.1
    have hE₀T : ∀ x y i sign j', (E₀T x y i).lift sign j' = (E i).lift sign j' :=
      fun x y i sign j' => (datumT x y i).property.2 sign j'
    -- the map's target family and the expanded tuple's estimates
    let G : PacketRequest m n k b → ℝ := Option.elim j₀ L.contextGrowthBound L.growthBound
    have hGshape : ∀ (o : Option ι) (L1 L2 : PacketRequest m n k b), L1.SameGrowthShape L2 →
        Option.elim o L.contextGrowthBound L.growthBound L1 =
          Option.elim o L.contextGrowthBound L.growthBound L2 := by
      intro o L1 L2 hL
      cases o with
      | none => exact L.contextGrowthBound_sameShape L1 L2 hL
      | some i => exact L.growthBound_sameShape i L1 L2 hL
    have hG : ∀ L1 L2 : PacketRequest m n k b, L1.SameGrowthShape L2 → G L1 = G L2 :=
      fun L1 L2 hL => hGshape j₀ L1 L2 hL
    let R₁ : PacketRequest m n k b := M.prepare (M.raised G R')
    have hPO₁ : (prepare R₁).Refines O := (hsrc R').trans hPO
    have hR₁ : (M.prepare (M.raised G R')).Refines O := (refines R₁).trans hPO₁
    have hR' : R'.Refines O := (refines' R').trans hPO
    obtain ⟨BT, hBT, hBTk⟩ := L.estimates (s' + 1) jT R₁ O hPO₁ hplan κ A E E₀T hgoodT hE₀T
    let seedT : ∀ x i, PacketEvaluation (Zt x).core
        ((A.weaken (PacketRequest.frameOverlay_refines_right hR₁) rfl).test i) :=
      fun x i => (recipeT x).target R₁ O hPO₁ (A.test i) (E i) (fun y => E₀T x y i)
        (fun y => hE₀T x y i)
    let pickT : Fin s' → Option (Fin (s' + 1)) := fun e =>
      if index' e = some none then none else some (Fin.castSucc e)
    let seedNew : ∀ e i, PacketEvaluation (Yst e).core
        ((A.weaken (PacketRequest.frameOverlay_refines_right hR') rfl).test i) :=
      fun e i => (ρst e).target R' O hPO (A.test i) (E i) (fun y => E₀ e y i)
        (fun y => hE₀ e y i)
    have hpickT : ∀ e x, pickT e = some x → Yst e = Zt x := by
      intro e x hx
      by_cases hye : index' e = some none
      · have hp : pickT e = none := by simp [pickT, hye]
        rw [hp] at hx
        simp at hx
      · have hxe : x = Fin.castSucc e := by
          have hp : pickT e = some (Fin.castSucc e) := by simp [pickT, hye]
          rw [hp] at hx
          exact (Option.some.inj hx).symm
        subst hxe
        show Option.elim (index' e) (FrameAtom.context C) (fun o => Option.elim o Y W) =
          Option.elim (jT (Fin.castSucc e)) (FrameAtom.context C) W
        rw [hjc e]
        cases hc : index' e with
        | none => rfl
        | some o =>
          cases o with
          | none => exact absurd hc hye
          | some i => rfl
    have hnewT : ∀ e, pickT e = none → Yst e = Y := by
      intro e hx
      by_cases hye : index' e = some none
      · show Option.elim (index' e) (FrameAtom.context C) (fun o => Option.elim o Y W) = Y
        rw [hye]
        rfl
      · have hp : pickT e = some (Fin.castSucc e) := by simp [pickT, hye]
        rw [hp] at hx
        simp at hx
    have hseedE : ∀ e i sign j, (seedT (Option.elim (pickT e) (Fin.last s') id) i).lift sign j =
        (E i).lift sign j := by
      intro e i sign j
      by_cases hye : index' e = some none
      · have hp : pickT e = none := by simp [pickT, hye]
        rw [hp]
        exact (recipeT (Fin.last s')).target_lifts R₁ O hPO₁ (A.test i) (E i)
          (fun y => E₀T (Fin.last s') y i) (fun y => hE₀T (Fin.last s') y i) sign j
      · have hp : pickT e = some (Fin.castSucc e) := by simp [pickT, hye]
        rw [hp]
        exact (recipeT (Fin.castSucc e)).target_lifts R₁ O hPO₁ (A.test i) (E i)
          (fun y => E₀T (Fin.castSucc e) y i) (fun y => hE₀T (Fin.castSucc e) y i) sign j
    have hliftT : ∀ e i sign j, (seedNew e i).lift sign j =
        (seedT (Option.elim (pickT e) (Fin.last s') id) i).lift sign j := by
      intro e i sign j
      rw [hseedE e i sign j]
      exact (ρst e).target_lifts R' O hPO (A.test i) (E i) (fun y => E₀ e y i)
        (fun y => hE₀ e y i) sign j
    have hc₀ : (Zt (Fin.last s')).core = P := by
      show (Option.elim (jT (Fin.last s')) (FrameAtom.context C) W).core = P
      rw [hjlast]
      exact hj₀
    have hGc : BT.growthBound (Fin.last s') = G := by
      have h := hBT (Fin.last s')
      simp only [hjlast] at h
      exact h
    obtain ⟨B', hgP, hgN, hcut⟩ := frameMapJoint_cutoffs Y M hM hMinv G hG R' O hR₁ hR' A Zt
      seedT BT (Fin.last s') hc₀ hGc Yst pickT seedNew hpickT hnewT hliftT
    refine ⟨B', fun e => ?_, fun e he i c => ?_⟩
    · by_cases hye : index' e = some none
      · have hp : pickT e = none := by simp [pickT, hye]
        dsimp only
        rw [hye]
        exact hgN e hp
      · have hp : pickT e = some (Fin.castSucc e) := by simp [pickT, hye]
        dsimp only
        refine (hgP e _ hp).trans ((hBT (Fin.castSucc e)).trans ?_)
        dsimp only
        rw [hjc e]
        cases hc : index' e with
        | none => rfl
        | some o =>
          cases o with
          | none => exact absurd hc hye
          | some i => rfl
    · have he' : index' e = none := he
      have hye : index' e ≠ some none := by simp [he']
      have hp : pickT e = some (Fin.castSucc e) := by simp [pickT, hye]
      have hjE : jT (Fin.castSucc e) = none := by rw [hjc e, he']; rfl
      have h1 := hcut e _ hp i
      have h2 := hBTk (Fin.castSucc e) hjE i
      have h3 := withContext_context_cut (prepare := prepare) (refines := refines)
        L.contextSource L.recipe (jT (Fin.castSucc e)) hjE R₁ O hPO₁ (A.test i) (E i)
        (fun y => E₀T (Fin.castSucc e) y i) (fun y => hE₀T (Fin.castSucc e) y i)
      have h4 := withContext_context_cut (prepare := prepare') (refines := refines')
        L.contextSource (SeedRecipe.withNew ρ (fun i => (L.recipe i).mono hprep)) (index' e) he'
        R' O hPO (A.test i) (E i) (fun y => E₀ e y i) (fun y => hE₀ e y i)
      exact congrFun (eq_of_heq (h1.trans ((heq_of_eq (funext h2)).trans (h3.trans h4.symm)))) c
  · intro R' O hPO hplan κ A E E₀ hgood hE₀
    have hno : ∀ e, index' e ≠ some none := fun e he => hpoly ⟨e, he⟩
    -- the statement's atoms and recipes, and the library's at `(index' e).bind id`
    let Yst : Fin s' → FrameAtom C := fun e =>
      Option.elim (index' e) (FrameAtom.context C) (fun o => Option.elim o Y W)
    let Zl : Fin s' → FrameAtom C := fun e =>
      Option.elim ((index' e).bind id) (FrameAtom.context C) W
    let ρst : ∀ e, SeedRecipe Src prepare' refines' (Yst e) := fun e =>
      SeedRecipe.withContext (SeedRecipe.context Src prepare' refines' L.contextSource)
        (SeedRecipe.withNew ρ (fun i => (L.recipe i).mono hprep)) (index' e)
    let ρl : ∀ e, SeedRecipe Src prepare refines (Zl e) := fun e =>
      SeedRecipe.withContext (SeedRecipe.context Src prepare refines L.contextSource) L.recipe
        ((index' e).bind id)
    let srcSt : Option (Option ι) → SourceList := fun o =>
      ⟨(SeedRecipe.withContext (SeedRecipe.context Src prepare' refines' L.contextSource)
          (SeedRecipe.withNew ρ (fun i => (L.recipe i).mono hprep)) o).sourceCount,
        (SeedRecipe.withContext (SeedRecipe.context Src prepare' refines' L.contextSource)
          (SeedRecipe.withNew ρ (fun i => (L.recipe i).mono hprep)) o).source⟩
    let srcL : Option ι → SourceList := fun o =>
      ⟨(SeedRecipe.withContext (SeedRecipe.context Src prepare refines L.contextSource)
          L.recipe o).sourceCount,
        (SeedRecipe.withContext (SeedRecipe.context Src prepare refines L.contextSource)
          L.recipe o).source⟩
    have hsrcEq : ∀ o : Option (Option ι), o ≠ some none → srcL (o.bind id) = srcSt o := by
      intro o ho
      cases o with
      | none => rfl
      | some o' =>
        cases o' with
        | none => exact absurd rfl ho
        | some i => rfl
    have hEqSrc (e : Fin s') :
        (⟨(ρl e).sourceCount, (ρl e).source⟩ : SourceList) =
          ⟨(ρst e).sourceCount, (ρst e).source⟩ :=
      hsrcEq (index' e) (hno e)
    let Datum (a : β) (i : κ) : Type :=
      {ev : PacketEvaluation (Src a).core (A.test i) //
        (Src a).Good O (A.test i) ev ∧ ∀ sign j', ev.lift sign j' = (E i).lift sign j'}
    have castDatum {a a' : β} (h : a = a') {i : κ} (d : Datum a i) : Datum a' i := by
      cases h
      exact d
    have datumSt (e : Fin s') (x : Fin (ρst e).sourceCount) (i : κ) :
        Datum ((ρst e).source x) i :=
      ⟨E₀ e x i, hgood e x i, fun sign j' => hE₀ e x i sign j'⟩
    have datumL (e : Fin s') (x : Fin (ρl e).sourceCount) (i : κ) :
        Datum ((ρl e).source x) i := by
      have hcount := congrArg (fun z : SourceList => z.1) (hEqSrc e)
      have hs := sourceListApply (hEqSrc e) x
      exact castDatum hs.symm (datumSt e (Fin.cast hcount x) i)
    let E₀L : ∀ e x i, PacketEvaluation (Src ((ρl e).source x)).core (A.test i) :=
      fun e x i => (datumL e x i).val
    have hgoodL : ∀ e x i, (Src ((ρl e).source x)).Good O (A.test i) (E₀L e x i) :=
      fun e x i => (datumL e x i).property.1
    have hE₀L : ∀ e x i sign j', (E₀L e x i).lift sign j' = (E i).lift sign j' :=
      fun e x i sign j' => (datumL e x i).property.2 sign j'
    obtain ⟨BL, hBL, hBLk⟩ := L.estimates s' (fun e => (index' e).bind id) R' O
      ((hprep R').trans hPO) hplan κ A E E₀L hgoodL hE₀L
    have hYZ : ∀ e, Yst e = Zl e := by
      intro e
      show Option.elim (index' e) (FrameAtom.context C) (fun o => Option.elim o Y W) =
        Option.elim ((index' e).bind id) (FrameAtom.context C) W
      cases hc : index' e with
      | none => rfl
      | some o =>
        cases o with
        | none => exact absurd hc (hno e)
        | some i => rfl
    obtain ⟨B', hB'g, hB'h⟩ := FrameEstimates.transport BL Yst (fun e => e) hYZ
      (fun e i => (ρst e).target R' O hPO (A.test i) (E i) (fun x => E₀ e x i)
        (fun x => hE₀ e x i))
      (fun e i sign j' =>
        ((ρst e).target_lifts R' O hPO (A.test i) (E i) (fun x => E₀ e x i)
          (fun x => hE₀ e x i) sign j').trans
        (((ρl e).target_lifts R' O ((hprep R').trans hPO) (A.test i) (E i)
          (fun x => E₀L e x i) (fun x => hE₀L e x i) sign j').symm))
    refine ⟨B', fun e => ?_, fun e he i c => ?_⟩
    · refine (hB'g e).trans ((hBL e).trans ?_)
      dsimp only
      cases hc : index' e with
      | none => rfl
      | some o =>
        cases o with
        | none => exact absurd hc (hno e)
        | some i => rfl
    · have hjn : (index' e).bind id = none := by simp [he]
      have h1 := hB'h e i
      have h2 := hBLk e hjn i
      have h3 := withContext_context_cut (prepare := prepare) (refines := refines)
        L.contextSource L.recipe ((index' e).bind id) hjn R' O ((hprep R').trans hPO)
        (A.test i) (E i) (fun x => E₀L e x i) (fun x => hE₀L e x i)
      have h4 := withContext_context_cut (prepare := prepare') (refines := refines')
        L.contextSource (SeedRecipe.withNew ρ (fun i => (L.recipe i).mono hprep)) (index' e) he
        R' O hPO (A.test i) (E i) (fun x => E₀ e x i) (fun x => hE₀ e x i)
      exact congrFun (eq_of_heq (h1.trans ((heq_of_eq (funext h2)).trans (h3.trans h4.symm)))) c

end Hilbert16.FrameMaps
