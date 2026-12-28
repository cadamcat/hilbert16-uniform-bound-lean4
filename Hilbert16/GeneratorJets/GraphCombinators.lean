import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.GeneratorJets.SplitStatements
import Hilbert16.Graphs.FiniteJetGraphs
/-!
# Regular graph pullbacks, products and root graphs.

A regular graph can be pulled back along a continuous linear map, finitely
many graphs over one base multiply to a regular product graph, and positive
B-th roots form regular graphs. These supply the exact enlarged graphs of
the bounded terminal compiler; all branches are explicit, so no implicit
function theorem is invoked.
-/

noncomputable section

namespace Hilbert16.GeneratorJets

open Hilbert16.Blueprint Filter
open scoped Topology

/-- Appending two analytic functions on one set is analytic. -/
theorem analyticOnNhd_append {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p k : ℕ} {s : Set E} {f : E → Blueprint.Space p} {g : E → Blueprint.Space k}
    (hf : AnalyticOnNhd ℝ f s) (hg : AnalyticOnNhd ℝ g s) :
    AnalyticOnNhd ℝ (fun x => Fin.append (f x) (g x)) s := by
  apply AnalyticOnNhd.pi
  intro l
  by_cases hl : l.val < p
  · have hcast : Fin.castAdd k ⟨l.val, hl⟩ = l := Fin.ext (by simp [Fin.val_castAdd])
    have hfun : (fun x : E => Fin.append (f x) (g x) l) =
        (fun x => f x ⟨l.val, hl⟩) := by
      funext x
      have e : Fin.append (f x) (g x) (Fin.castAdd k ⟨l.val, hl⟩) = f x ⟨l.val, hl⟩ :=
        Fin.append_left _ _ _
      rwa [hcast] at e
    rw [hfun]
    exact (ContinuousLinearMap.proj ⟨l.val, hl⟩).comp_analyticOnNhd hf
  · push Not at hl
    have hj : l.val - p < k := by
      have hlt := l.isLt
      omega
    have hnat : Fin.natAdd p ⟨l.val - p, hj⟩ = l := by
      apply Fin.ext
      simp only [Fin.val_natAdd]
      omega
    have hfun : (fun x : E => Fin.append (f x) (g x) l) =
        (fun x => g x ⟨l.val - p, hj⟩) := by
      funext x
      have e : Fin.append (f x) (g x) (Fin.natAdd p ⟨l.val - p, hj⟩) =
          g x ⟨l.val - p, hj⟩ :=
        Fin.append_right _ _ _
      rwa [hnat] at e
    rw [hfun]
    exact (ContinuousLinearMap.proj ⟨l.val - p, hj⟩).comp_analyticOnNhd hg

namespace PullbackGraph

variable {N p k : ℕ}

/-- The pulled-back lift map. -/
private def liftW (L : Blueprint.Space N →L[ℝ] Blueprint.Space p) :
    Blueprint.Space (N + k) → Blueprint.Space (p + k) :=
  fun w => Fin.append ((L.comp (Hilbert16.Graphs.firstBlockCLM N k)) w)
    ((Hilbert16.Graphs.lastBlockCLM N k) w)

private theorem liftW_analytic (L : Blueprint.Space N →L[ℝ] Blueprint.Space p) :
    AnalyticOnNhd ℝ (liftW (N := N) (p := p) (k := k) L) Set.univ :=
  analyticOnNhd_append ((L.comp (Hilbert16.Graphs.firstBlockCLM N k)).analyticOnNhd Set.univ)
    ((Hilbert16.Graphs.lastBlockCLM N k).analyticOnNhd Set.univ)

private theorem first_append (L : Blueprint.Space N →L[ℝ] Blueprint.Space p)
    (x : Blueprint.Space N) (y : Blueprint.Space k) :
    (L.comp (Hilbert16.Graphs.firstBlockCLM N k)) (Fin.append x y) = L x := by
  have hfirst : (Hilbert16.Graphs.firstBlockCLM N k) (Fin.append x y) = x := by
    funext i
    simp [Hilbert16.Graphs.firstBlockCLM, Fin.append_left]
  rw [ContinuousLinearMap.comp_apply, hfirst]

private theorem last_append (x : Blueprint.Space N) (y : Blueprint.Space k) :
    (Hilbert16.Graphs.lastBlockCLM N k) (Fin.append x y) = y := by
  funext j
  simp [Hilbert16.Graphs.lastBlockCLM, Fin.append_right]

private theorem liftW_append (L : Blueprint.Space N →L[ℝ] Blueprint.Space p)
    (x : Blueprint.Space N) (y : Blueprint.Space k) :
    liftW L (Fin.append x y) = Fin.append (L x) y := by
  simp [liftW, first_append L x y, last_append x y]

/-- The pullback regular graph. -/
private def pullback (g : Blueprint.RegularGraph p k)
    (L : Blueprint.Space N →L[ℝ] Blueprint.Space p) : Blueprint.RegularGraph N k where
  base := L ⁻¹' g.base
  base_open := g.base_open.preimage L.continuous
  branch := fun x => g.branch (L x)
  branch_analytic := AnalyticOnNhd.comp g.branch_analytic (L.analyticOnNhd _)
    (fun x hx => hx)
  equation := fun w => g.equation (liftW L w)
  ambient := liftW L ⁻¹' g.ambient
  ambient_open := g.ambient_open.preimage
    ((Fin.continuous_append p k).comp
      (((L.comp (Hilbert16.Graphs.firstBlockCLM N k)).continuous).prodMk
        (Hilbert16.Graphs.lastBlockCLM N k).continuous))
  equation_analytic := AnalyticOnNhd.comp g.equation_analytic
    ((liftW_analytic L).mono (Set.subset_univ _)) (fun w hw => hw)
  tied := by
    intro x hx
    have hLx : L x ∈ g.base := hx
    obtain ⟨hamb, hzero⟩ := g.tied (L x) hLx
    constructor
    · show liftW L (Fin.append x (g.branch (L x))) ∈ g.ambient
      rw [liftW_append L]
      exact hamb
    · show g.equation (liftW L (Fin.append x (g.branch (L x)))) = 0
      rw [liftW_append L]
      exact hzero
  regular := by
    intro x hx
    have hLx : L x ∈ g.base := hx
    have hfun2 : (fun y => g.equation (liftW L (Fin.append x y))) =
        (fun y => g.equation (Fin.append (L x) y)) := funext (fun y => by
          rw [liftW_append L])
    have hbij := g.regular (L x) hLx
    beta_reduce
    rw [hfun2]
    exact hbij
  unique := by
    intro x hx y hy hzero
    have hLx : L x ∈ g.base := hx
    have hamb : Fin.append (L x) y ∈ g.ambient := by
      have hmem : liftW L (Fin.append x y) ∈ g.ambient := hy
      rw [liftW_append L] at hmem
      exact hmem
    have hzero' : g.equation (Fin.append (L x) y) = 0 := by
      have hmem : g.equation (liftW L (Fin.append x y)) = 0 := hzero
      rw [liftW_append L] at hmem
      exact hmem
    have huniq := g.unique (L x) hLx y hamb hzero'
    simpa using huniq

end PullbackGraph

/-- M1 bridge. -/
theorem M1_proof : pullbackGraphStatement := by
  intro N p k g L
  refine ⟨PullbackGraph.pullback g L, rfl, fun x => rfl, fun z => rfl⟩

namespace ProductGraph

variable {N k₁ k₂ : ℕ}

/-- First block of an adjoined tuple. -/
private def take₁ : Blueprint.Space (k₁ + k₂) →L[ℝ] Blueprint.Space k₁ :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd k₂ i)

/-- Second block of an adjoined tuple. -/
private def take₂ : Blueprint.Space (k₁ + k₂) →L[ℝ] Blueprint.Space k₂ :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Fin.natAdd k₁ j)

private theorem take₁_append (a : Blueprint.Space k₁) (b : Blueprint.Space k₂) :
    take₁ (Fin.append a b) = a := by
  funext i
  simp [take₁, Fin.append_left]

private theorem take₂_append (a : Blueprint.Space k₁) (b : Blueprint.Space k₂) :
    take₂ (Fin.append a b) = b := by
  funext j
  simp [take₂, Fin.append_right]

/-- Splitting and re-appending recovers the tuple. -/
private theorem append_split (y : Blueprint.Space (k₁ + k₂)) :
    Fin.append (fun i => y (Fin.castAdd k₂ i)) (fun j => y (Fin.natAdd k₁ j)) = y := by
  funext l
  by_cases hl : l.val < k₁
  · have hcast : Fin.castAdd k₂ ⟨l.val, hl⟩ = l := Fin.ext (by simp [Fin.val_castAdd])
    rw [← hcast, Fin.append_left]
  · push Not at hl
    have hle : k₁ ≤ l.val := hl
    have hj : l.val - k₁ < k₂ := by
      have hlt := l.isLt
      omega
    have hnat : Fin.natAdd k₁ ⟨l.val - k₁, hj⟩ = l := by
      apply Fin.ext
      simp only [Fin.val_natAdd]
      omega
    rw [← hnat, Fin.append_right]

/-- Product branch. -/
private def prodBranch (g₁ : Blueprint.RegularGraph N k₁) (g₂ : Blueprint.RegularGraph N k₂)
    (x : Blueprint.Space N) : Blueprint.Space (k₁ + k₂) :=
  Fin.append (g₁.branch x) (g₂.branch x)

/-- First block equation lift. -/
private def prodLift₁ (x : Blueprint.Space N) (y : Blueprint.Space (k₁ + k₂)) :
    Blueprint.Space (N + k₁) :=
  Fin.append x (take₁ y)

/-- Second block equation lift. -/
private def prodLift₂ (x : Blueprint.Space N) (y : Blueprint.Space (k₁ + k₂)) :
    Blueprint.Space (N + k₂) :=
  Fin.append x (take₂ y)

/-- Product equation. -/
private def prodEquation (g₁ : Blueprint.RegularGraph N k₁) (g₂ : Blueprint.RegularGraph N k₂)
    (w : Blueprint.Space (N + (k₁ + k₂))) : Blueprint.Space (k₁ + k₂) :=
  Fin.append
    (g₁.equation (prodLift₁ ((Hilbert16.Graphs.firstBlockCLM N (k₁ + k₂)) w)
      ((Hilbert16.Graphs.lastBlockCLM N (k₁ + k₂)) w)))
    (g₂.equation (prodLift₂ ((Hilbert16.Graphs.firstBlockCLM N (k₁ + k₂)) w)
      ((Hilbert16.Graphs.lastBlockCLM N (k₁ + k₂)) w)))

/-- Product ambient. -/
private def prodAmbient (g₁ : Blueprint.RegularGraph N k₁) (g₂ : Blueprint.RegularGraph N k₂) :
    Set (Blueprint.Space (N + (k₁ + k₂))) :=
  (fun w => prodLift₁ ((Hilbert16.Graphs.firstBlockCLM N (k₁ + k₂)) w)
    ((Hilbert16.Graphs.lastBlockCLM N (k₁ + k₂)) w)) ⁻¹' g₁.ambient ∩
  (fun w => prodLift₂ ((Hilbert16.Graphs.firstBlockCLM N (k₁ + k₂)) w)
    ((Hilbert16.Graphs.lastBlockCLM N (k₁ + k₂)) w)) ⁻¹' g₂.ambient

private theorem first_append_prod (x : Blueprint.Space N) (y : Blueprint.Space (k₁ + k₂)) :
    (Hilbert16.Graphs.firstBlockCLM N (k₁ + k₂)) (Fin.append x y) = x := by
  funext i
  simp [Hilbert16.Graphs.firstBlockCLM, Fin.append_left]

private theorem last_append_prod (x : Blueprint.Space N) (y : Blueprint.Space (k₁ + k₂)) :
    (Hilbert16.Graphs.lastBlockCLM N (k₁ + k₂)) (Fin.append x y) = y := by
  funext j
  simp [Hilbert16.Graphs.lastBlockCLM, Fin.append_right]

private theorem prodLift₁_append (x : Blueprint.Space N)
    (b₁ : Blueprint.Space k₁) (b₂ : Blueprint.Space k₂) :
    prodLift₁ x (Fin.append b₁ b₂) = Fin.append x b₁ := by
  simp [prodLift₁, take₁_append]

private theorem prodLift₂_append (x : Blueprint.Space N)
    (b₁ : Blueprint.Space k₁) (b₂ : Blueprint.Space k₂) :
    prodLift₂ x (Fin.append b₁ b₂) = Fin.append x b₂ := by
  simp [prodLift₂, take₂_append]

private theorem prodAmbient_open (g₁ : Blueprint.RegularGraph N k₁)
    (g₂ : Blueprint.RegularGraph N k₂) : IsOpen (prodAmbient g₁ g₂) := by
  apply IsOpen.inter
  · apply g₁.ambient_open.preimage
    show Continuous (fun w : Blueprint.Space (N + (k₁ + k₂)) => Fin.append
      ((Hilbert16.Graphs.firstBlockCLM N (k₁ + k₂)) w)
      (take₁ ((Hilbert16.Graphs.lastBlockCLM N (k₁ + k₂)) w)))
    exact (Fin.continuous_append N k₁).comp
      (((Hilbert16.Graphs.firstBlockCLM N (k₁ + k₂)).continuous).prodMk
        ((take₁.comp (Hilbert16.Graphs.lastBlockCLM N (k₁ + k₂))).continuous))
  · apply g₂.ambient_open.preimage
    show Continuous (fun w : Blueprint.Space (N + (k₁ + k₂)) => Fin.append
      ((Hilbert16.Graphs.firstBlockCLM N (k₁ + k₂)) w)
      (take₂ ((Hilbert16.Graphs.lastBlockCLM N (k₁ + k₂)) w)))
    exact (Fin.continuous_append N k₂).comp
      (((Hilbert16.Graphs.firstBlockCLM N (k₁ + k₂)).continuous).prodMk
        ((take₂.comp (Hilbert16.Graphs.lastBlockCLM N (k₁ + k₂))).continuous))

private theorem prodEquation_analytic (g₁ : Blueprint.RegularGraph N k₁)
    (g₂ : Blueprint.RegularGraph N k₂) :
    AnalyticOnNhd ℝ (prodEquation g₁ g₂) (prodAmbient g₁ g₂) := by
  apply analyticOnNhd_append
  · apply AnalyticOnNhd.comp g₁.equation_analytic _ (fun w hw => hw.1)
    apply analyticOnNhd_append
    · exact ((Hilbert16.Graphs.firstBlockCLM N (k₁ + k₂)).analyticOnNhd _)
    · exact (take₁.comp
        (Hilbert16.Graphs.lastBlockCLM N (k₁ + k₂))).analyticOnNhd _
  · apply AnalyticOnNhd.comp g₂.equation_analytic _ (fun w hw => hw.2)
    apply analyticOnNhd_append
    · exact ((Hilbert16.Graphs.firstBlockCLM N (k₁ + k₂)).analyticOnNhd _)
    · exact (take₂.comp
        (Hilbert16.Graphs.lastBlockCLM N (k₁ + k₂))).analyticOnNhd _

private theorem prod_tied (g₁ : Blueprint.RegularGraph N k₁) (g₂ : Blueprint.RegularGraph N k₂)
    (x : Blueprint.Space N) (hx₁ : x ∈ g₁.base) (hx₂ : x ∈ g₂.base) :
    Fin.append x (prodBranch g₁ g₂ x) ∈ prodAmbient g₁ g₂ ∧
      prodEquation g₁ g₂ (Fin.append x (prodBranch g₁ g₂ x)) = 0 := by
  obtain ⟨hamb₁, hzero₁⟩ := g₁.tied x hx₁
  obtain ⟨hamb₂, hzero₂⟩ := g₂.tied x hx₂
  have e : prodBranch g₁ g₂ x = Fin.append (g₁.branch x) (g₂.branch x) := rfl
  constructor
  · show _ ∈ _ ∩ _
    constructor
    · show prodLift₁ _ _ ∈ g₁.ambient
      have hfirst : (Hilbert16.Graphs.firstBlockCLM N (k₁ + k₂))
          (Fin.append x (Fin.append (g₁.branch x) (g₂.branch x))) = x :=
        first_append_prod x _
      have hlast : (Hilbert16.Graphs.lastBlockCLM N (k₁ + k₂))
          (Fin.append x (Fin.append (g₁.branch x) (g₂.branch x))) =
          Fin.append (g₁.branch x) (g₂.branch x) :=
        last_append_prod x _
      simp only [prodLift₁, prodBranch, hfirst, hlast, take₁_append]
      exact hamb₁
    · show prodLift₂ _ _ ∈ g₂.ambient
      have hfirst : (Hilbert16.Graphs.firstBlockCLM N (k₁ + k₂))
          (Fin.append x (Fin.append (g₁.branch x) (g₂.branch x))) = x :=
        first_append_prod x _
      have hlast : (Hilbert16.Graphs.lastBlockCLM N (k₁ + k₂))
          (Fin.append x (Fin.append (g₁.branch x) (g₂.branch x))) =
          Fin.append (g₁.branch x) (g₂.branch x) :=
        last_append_prod x _
      simp only [prodLift₂, prodBranch, hfirst, hlast, take₂_append]
      exact hamb₂
  · have ef : (Hilbert16.Graphs.firstBlockCLM N (k₁ + k₂))
        (Fin.append x (prodBranch g₁ g₂ x)) = x := by
      rw [e]; exact first_append_prod x _
    have el : (Hilbert16.Graphs.lastBlockCLM N (k₁ + k₂))
        (Fin.append x (prodBranch g₁ g₂ x)) = prodBranch g₁ g₂ x := by
      rw [e]; exact last_append_prod x _
    have e₁ : g₁.equation (prodLift₁ x (prodBranch g₁ g₂ x)) = 0 := by
      rw [e, prodLift₁_append]
      exact hzero₁
    have e₂ : g₂.equation (prodLift₂ x (prodBranch g₁ g₂ x)) = 0 := by
      rw [e, prodLift₂_append]
      exact hzero₂
    have efull : prodEquation g₁ g₂ (Fin.append x (prodBranch g₁ g₂ x)) =
        Fin.append (g₁.equation (prodLift₁ x (prodBranch g₁ g₂ x)))
          (g₂.equation (prodLift₂ x (prodBranch g₁ g₂ x))) := by
      simp [prodEquation, ef, el]
    rw [efull, e₁, e₂]
    funext l
    by_cases hl : l.val < k₁
    · have hcast : Fin.castAdd k₂ ⟨l.val, hl⟩ = l := Fin.ext (by simp [Fin.val_castAdd])
      rw [← hcast, Fin.append_left]
      rfl
    · push Not at hl
      have hj : l.val - k₁ < k₂ := by
        have hlt := l.isLt
        omega
      have hnat : Fin.natAdd k₁ ⟨l.val - k₁, hj⟩ = l := by
        apply Fin.ext
        simp only [Fin.val_natAdd]
        omega
      rw [← hnat, Fin.append_right]
      rfl

/-- Append as a continuous linear map on pairs. -/
private def appendCLM : (Blueprint.Space k₁ × Blueprint.Space k₂) →L[ℝ]
    Blueprint.Space (k₁ + k₂) where
  toFun p := Fin.append p.1 p.2
  map_add' p q := by
    show Fin.append (p + q).1 (p + q).2 = Fin.append p.1 p.2 + Fin.append q.1 q.2
    funext l
    by_cases hl : l.val < k₁
    · have hcast : Fin.castAdd k₂ ⟨l.val, hl⟩ = l := Fin.ext (by simp [Fin.val_castAdd])
      rw [← hcast, Pi.add_apply, Fin.append_left, Fin.append_left, Fin.append_left]
      rfl
    · push Not at hl
      have hj : l.val - k₁ < k₂ := by
        have hlt := l.isLt
        omega
      have hnat : Fin.natAdd k₁ ⟨l.val - k₁, hj⟩ = l := by
        apply Fin.ext
        simp only [Fin.val_natAdd]
        omega
      rw [← hnat, Pi.add_apply, Fin.append_right, Fin.append_right, Fin.append_right]
      rfl
  map_smul' c p := by
    show Fin.append (c • p).1 (c • p).2 = c • Fin.append p.1 p.2
    funext l
    by_cases hl : l.val < k₁
    · have hcast : Fin.castAdd k₂ ⟨l.val, hl⟩ = l := Fin.ext (by simp [Fin.val_castAdd])
      rw [← hcast, Pi.smul_apply, Fin.append_left, Fin.append_left]
      simp [Pi.smul_apply, smul_eq_mul]
    · push Not at hl
      have hj : l.val - k₁ < k₂ := by
        have hlt := l.isLt
        omega
      have hnat : Fin.natAdd k₁ ⟨l.val - k₁, hj⟩ = l := by
        apply Fin.ext
        simp only [Fin.val_natAdd]
        omega
      rw [← hnat, Pi.smul_apply, Fin.append_right, Fin.append_right]
      simp [Pi.smul_apply, smul_eq_mul]
  cont := (Fin.continuous_append k₁ k₂).comp
    (continuous_fst.prodMk continuous_snd)

/-- A constant left block adjoined to a variable right block is analytic. -/
theorem analyticAt_append_left_const {M r : ℕ} (x : Blueprint.Space M)
    (v₀ : Blueprint.Space r) :
    AnalyticAt ℝ (fun v : Blueprint.Space r => Fin.append x v) v₀ := by
  apply AnalyticAt.pi
  intro l
  by_cases hl : l.val < M
  · have hcast : Fin.castAdd r ⟨l.val, hl⟩ = l := Fin.ext (by simp [Fin.val_castAdd])
    have hfun : (fun v : Blueprint.Space r => Fin.append x v l) = fun _ => x ⟨l.val, hl⟩ := by
      funext v
      have e : Fin.append x v (Fin.castAdd r ⟨l.val, hl⟩) = x ⟨l.val, hl⟩ :=
        Fin.append_left _ _ _
      rwa [hcast] at e
    rw [hfun]
    exact analyticAt_const
  · push Not at hl
    have hj : l.val - M < r := by
      have hlt := l.isLt
      omega
    have hnat : Fin.natAdd M (⟨l.val - M, hj⟩ : Fin r) = l := by
      apply Fin.ext
      simp only [Fin.val_natAdd]
      omega
    have hfun : (fun v : Blueprint.Space r => Fin.append x v l) =
        (fun v => v (⟨l.val - M, hj⟩ : Fin r)) := by
      funext v
      have e : Fin.append x v (Fin.natAdd M (⟨l.val - M, hj⟩ : Fin r)) =
          v (⟨l.val - M, hj⟩ : Fin r) :=
        Fin.append_right _ _ _
      rwa [hnat] at e
    rw [hfun]
    exact ((ContinuousLinearMap.proj (⟨l.val - M, hj⟩ : Fin r)) :
      Blueprint.Space r →L[ℝ] ℝ).analyticAt _

private theorem prod_regular_aux (g₁ : Blueprint.RegularGraph N k₁)
    (g₂ : Blueprint.RegularGraph N k₂)
    (x : Blueprint.Space N) (hx₁ : x ∈ g₁.base) (hx₂ : x ∈ g₂.base) :
    Function.Bijective (fderiv ℝ (fun y => prodEquation g₁ g₂ (Fin.append x y))
      (prodBranch g₁ g₂ x)) := by
  have hW₁ : prodLift₁ ((Hilbert16.Graphs.firstBlockCLM N (k₁ + k₂))
        (Fin.append x (prodBranch g₁ g₂ x)))
      ((Hilbert16.Graphs.lastBlockCLM N (k₁ + k₂))
        (Fin.append x (prodBranch g₁ g₂ x))) ∈ g₁.ambient :=
    (prod_tied g₁ g₂ x hx₁ hx₂).1.1
  rw [first_append_prod, last_append_prod] at hW₁
  have hW₂ : prodLift₂ ((Hilbert16.Graphs.firstBlockCLM N (k₁ + k₂))
        (Fin.append x (prodBranch g₁ g₂ x)))
      ((Hilbert16.Graphs.lastBlockCLM N (k₁ + k₂))
        (Fin.append x (prodBranch g₁ g₂ x))) ∈ g₂.ambient :=
    (prod_tied g₁ g₂ x hx₁ hx₂).1.2
  rw [first_append_prod, last_append_prod] at hW₂
  have hmem₁ : Fin.append x (take₁ (prodBranch g₁ g₂ x)) ∈ g₁.ambient := hW₁
  have hmem₂ : Fin.append x (take₂ (prodBranch g₁ g₂ x)) ∈ g₂.ambient := hW₂
  have hdiff₁ : DifferentiableAt ℝ (fun v => g₁.equation (Fin.append x v))
      (take₁ (prodBranch g₁ g₂ x)) := by
    have hana : AnalyticAt ℝ (fun v => g₁.equation (Fin.append x v))
        (take₁ (prodBranch g₁ g₂ x)) :=
      (g₁.equation_analytic _ hmem₁).comp
        (analyticAt_append_left_const x (take₁ (prodBranch g₁ g₂ x)))
    exact hana.differentiableAt
  have hdiff₂ : DifferentiableAt ℝ (fun v => g₂.equation (Fin.append x v))
      (take₂ (prodBranch g₁ g₂ x)) := by
    have hana : AnalyticAt ℝ (fun v => g₂.equation (Fin.append x v))
        (take₂ (prodBranch g₁ g₂ x)) :=
      (g₂.equation_analytic _ hmem₂).comp
        (analyticAt_append_left_const x (take₂ (prodBranch g₁ g₂ x)))
    exact hana.differentiableAt
  have hF₁ : HasFDerivAt (fun y => g₁.equation (prodLift₁ x y))
      ((fderiv ℝ (fun v => g₁.equation (Fin.append x v))
        (take₁ (prodBranch g₁ g₂ x))).comp take₁) (prodBranch g₁ g₂ x) :=
    (hdiff₁.hasFDerivAt).comp _ take₁.hasFDerivAt
  have hF₂ : HasFDerivAt (fun y => g₂.equation (prodLift₂ x y))
      ((fderiv ℝ (fun v => g₂.equation (Fin.append x v))
        (take₂ (prodBranch g₁ g₂ x))).comp take₂) (prodBranch g₁ g₂ x) :=
    (hdiff₂.hasFDerivAt).comp _ take₂.hasFDerivAt
  have hP : HasFDerivAt
      (fun y => (g₁.equation (prodLift₁ x y), g₂.equation (prodLift₂ x y)))
      (ContinuousLinearMap.prod
        ((fderiv ℝ (fun v => g₁.equation (Fin.append x v))
          (take₁ (prodBranch g₁ g₂ x))).comp take₁)
        ((fderiv ℝ (fun v => g₂.equation (Fin.append x v))
          (take₂ (prodBranch g₁ g₂ x))).comp take₂)) (prodBranch g₁ g₂ x) :=
    hF₁.prodMk hF₂
  have Feq : (fun y => prodEquation g₁ g₂ (Fin.append x y)) =
      (fun y => Fin.append (g₁.equation (prodLift₁ x y))
        (g₂.equation (prodLift₂ x y))) := by
    funext y
    simp only [prodEquation, first_append_prod, last_append_prod]
  have Feq2 : (fun y => Fin.append (g₁.equation (prodLift₁ x y))
        (g₂.equation (prodLift₂ x y))) =
      ⇑appendCLM ∘ (fun y => (g₁.equation (prodLift₁ x y),
        g₂.equation (prodLift₂ x y))) := rfl
  have hDeq : fderiv ℝ (fun y => prodEquation g₁ g₂ (Fin.append x y))
      (prodBranch g₁ g₂ x) =
      appendCLM.comp (((fderiv ℝ (fun v => g₁.equation (Fin.append x v))
        (take₁ (prodBranch g₁ g₂ x))).comp take₁).prod
        ((fderiv ℝ (fun v => g₂.equation (Fin.append x v))
        (take₂ (prodBranch g₁ g₂ x))).comp take₂)) := by
    rw [Feq, Feq2, fderiv_comp _ appendCLM.differentiableAt hP.differentiableAt,
      hP.fderiv, appendCLM.hasFDerivAt.fderiv]
  rw [hDeq]
  have tb₁ : take₁ (prodBranch g₁ g₂ x) = g₁.branch x := by
    simp only [prodBranch, take₁_append]
  have tb₂ : take₂ (prodBranch g₁ g₂ x) = g₂.branch x := by
    simp only [prodBranch, take₂_append]
  rw [tb₁, tb₂]
  have hD₁ : Function.Bijective
      (fderiv ℝ (fun v => g₁.equation (Fin.append x v)) (g₁.branch x)) :=
    g₁.regular x hx₁
  have hD₂ : Function.Bijective
      (fderiv ℝ (fun v => g₂.equation (Fin.append x v)) (g₂.branch x)) :=
    g₂.regular x hx₂
  have Dapply : ∀ y : Blueprint.Space (k₁ + k₂),
      (appendCLM.comp (((fderiv ℝ (fun v => g₁.equation (Fin.append x v))
        (g₁.branch x)).comp take₁).prod
        ((fderiv ℝ (fun v => g₂.equation (Fin.append x v))
        (g₂.branch x)).comp take₂))) y =
      Fin.append ((fderiv ℝ (fun v => g₁.equation (Fin.append x v))
        (g₁.branch x)) (take₁ y))
        ((fderiv ℝ (fun v => g₂.equation (Fin.append x v))
        (g₂.branch x)) (take₂ y)) := fun y => rfl
  have t₁ : ∀ y : Blueprint.Space (k₁ + k₂),
      take₁ y = (fun i => y (Fin.castAdd k₂ i)) := fun y => rfl
  have t₂ : ∀ y : Blueprint.Space (k₁ + k₂),
      take₂ y = (fun j => y (Fin.natAdd k₁ j)) := fun y => rfl
  constructor
  · intro a b hab
    have e₁ : (fderiv ℝ (fun v => g₁.equation (Fin.append x v)) (g₁.branch x))
        (take₁ a) =
        (fderiv ℝ (fun v => g₁.equation (Fin.append x v)) (g₁.branch x))
        (take₁ b) := by
      have h := congrArg take₁ hab
      rw [Dapply, Dapply, take₁_append, take₁_append] at h
      exact h
    have e₂ : (fderiv ℝ (fun v => g₂.equation (Fin.append x v)) (g₂.branch x))
        (take₂ a) =
        (fderiv ℝ (fun v => g₂.equation (Fin.append x v)) (g₂.branch x))
        (take₂ b) := by
      have h := congrArg take₂ hab
      rw [Dapply, Dapply, take₂_append, take₂_append] at h
      exact h
    have q₁ : take₁ a = take₁ b := hD₁.injective e₁
    have q₂ : take₂ a = take₂ b := hD₂.injective e₂
    have sa : a = Fin.append (fun i => a (Fin.castAdd k₂ i))
        (fun j => a (Fin.natAdd k₁ j)) := (append_split a).symm
    have sb : b = Fin.append (fun i => b (Fin.castAdd k₂ i))
        (fun j => b (Fin.natAdd k₁ j)) := (append_split b).symm
    rw [← t₁ a, ← t₂ a, q₁, q₂] at sa
    rw [sa, t₁ b, t₂ b]
    exact sb.symm
  · intro w
    obtain ⟨a₁, ha₁⟩ := hD₁.surjective (take₁ w)
    obtain ⟨a₂, ha₂⟩ := hD₂.surjective (take₂ w)
    refine ⟨Fin.append a₁ a₂, ?_⟩
    rw [Dapply, take₁_append, take₂_append, ha₁, ha₂, t₁ w, t₂ w]
    exact append_split w

/-- The product regular graph. -/
private def product (g₁ : Blueprint.RegularGraph N k₁) (g₂ : Blueprint.RegularGraph N k₂) :
    Blueprint.RegularGraph N (k₁ + k₂) where
  base := g₁.base ∩ g₂.base
  base_open := g₁.base_open.inter g₂.base_open
  branch := prodBranch g₁ g₂
  branch_analytic := analyticOnNhd_append
    (g₁.branch_analytic.mono Set.inter_subset_left)
    (g₂.branch_analytic.mono Set.inter_subset_right)
  equation := prodEquation g₁ g₂
  ambient := prodAmbient g₁ g₂
  ambient_open := prodAmbient_open g₁ g₂
  equation_analytic := prodEquation_analytic g₁ g₂
  tied := by
    intro x hx
    obtain ⟨hx₁, hx₂⟩ := hx
    exact prod_tied g₁ g₂ x hx₁ hx₂
  regular := by
    intro x hx
    obtain ⟨hx₁, hx₂⟩ := hx
    exact prod_regular_aux g₁ g₂ x hx₁ hx₂
  unique := by
    intro x hx y hy hzero
    obtain ⟨hx₁, hx₂⟩ := hx
    have h₁ : prodLift₁ ((Hilbert16.Graphs.firstBlockCLM N (k₁ + k₂))
          (Fin.append x y))
        ((Hilbert16.Graphs.lastBlockCLM N (k₁ + k₂)) (Fin.append x y)) ∈
        g₁.ambient := hy.1
    rw [first_append_prod, last_append_prod] at h₁
    have h₂ : prodLift₂ ((Hilbert16.Graphs.firstBlockCLM N (k₁ + k₂))
          (Fin.append x y))
        ((Hilbert16.Graphs.lastBlockCLM N (k₁ + k₂)) (Fin.append x y)) ∈
        g₂.ambient := hy.2
    rw [first_append_prod, last_append_prod] at h₂
    have hz : Fin.append (g₁.equation (prodLift₁ x y))
        (g₂.equation (prodLift₂ x y)) = 0 := by
      have hze : prodEquation g₁ g₂ (Fin.append x y) = 0 := hzero
      rw [show prodEquation g₁ g₂ (Fin.append x y) =
          Fin.append (g₁.equation (prodLift₁ x y))
            (g₂.equation (prodLift₂ x y)) from by
        simp [prodEquation, first_append_prod, last_append_prod]] at hze
      exact hze
    have e₁ : g₁.equation (prodLift₁ x y) = 0 := by
      have h := congrArg take₁ hz
      simp only [take₁_append, map_zero] at h
      exact h
    have e₂ : g₂.equation (prodLift₂ x y) = 0 := by
      have h := congrArg take₂ hz
      simp only [take₂_append, map_zero] at h
      exact h
    have q₁ : take₁ y = g₁.branch x := by
      have hmem : Fin.append x (take₁ y) ∈ g₁.ambient := h₁
      have hz1 : g₁.equation (Fin.append x (take₁ y)) = 0 := e₁
      exact g₁.unique x hx₁ (take₁ y) hmem hz1
    have q₂ : take₂ y = g₂.branch x := by
      have hmem : Fin.append x (take₂ y) ∈ g₂.ambient := h₂
      have hz1 : g₂.equation (Fin.append x (take₂ y)) = 0 := e₂
      exact g₂.unique x hx₂ (take₂ y) hmem hz1
    have e : y = Fin.append (take₁ y) (take₂ y) := by
      have s := append_split y
      have b1 : take₁ y = (fun i => y (Fin.castAdd k₂ i)) := rfl
      have b2 : take₂ y = (fun j => y (Fin.natAdd k₁ j)) := rfl
      rw [b1, b2]
      exact s.symm
    rw [e, q₁, q₂]
    rfl

end ProductGraph

/-- M2 bridge. -/
theorem M2_proof : productGraphStatement := by
  intro N k₁ k₂ g₁ g₂
  refine ⟨ProductGraph.product g₁ g₂, rfl, fun x => rfl⟩

/-- The trivial zero-dimensional regular graph. -/
private def trivGraph (N : ℕ) : Blueprint.RegularGraph N 0 where
  base := Set.univ
  base_open := isOpen_univ
  branch := fun _ => 0
  branch_analytic := analyticOnNhd_const
  equation := fun _ => 0
  ambient := Set.univ
  ambient_open := isOpen_univ
  equation_analytic := analyticOnNhd_const
  tied := by
    intro x hx
    exact ⟨Set.mem_univ _, rfl⟩
  regular := by
    intro x hx
    constructor
    · intro a b _
      funext i
      exact Fin.elim0 i
    · intro y
      refine ⟨0, ?_⟩
      funext i
      exact Fin.elim0 i
  unique := by
    intro x hx y hy hzero
    funext i
    exact Fin.elim0 i

/-- M2fam: finite products of regular graphs over one base. -/
theorem M2fam_proof : productFamilyGraphStatement := by
  classical
  intro N ι _ k g
  have key : ∀ s : Finset ι, ∃ (K : ℕ) (h : Blueprint.RegularGraph N K),
      h.base = ⋂ i ∈ s, ((g i).base) := by
    intro s
    refine Finset.induction ?_ ?_ s
    · refine ⟨0, trivGraph N, ?_⟩
      simp [trivGraph]
    · intro a t ha ih
      obtain ⟨K, h, hh⟩ := ih
      obtain ⟨h', hb, -⟩ := M2_proof h (g a)
      refine ⟨K + k a, h', ?_⟩
      rw [hb, hh]
      ext z
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · rintro ⟨hz, hza⟩ i hi
        rcases Finset.mem_insert.mp hi with rfl | hit
        · exact hza
        · exact hz i hit
      · intro hz
        refine ⟨fun i hi => hz i (Finset.mem_insert_of_mem hi),
          hz a (Finset.mem_insert_self a t)⟩
  obtain ⟨K, h, hh⟩ := key Finset.univ
  refine ⟨K, h, ?_⟩
  rw [hh]
  simp [Finset.mem_univ]

end Hilbert16.GeneratorJets
