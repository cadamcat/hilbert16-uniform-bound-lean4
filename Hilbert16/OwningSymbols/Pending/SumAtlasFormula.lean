import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.SumAtlasDef
import Hilbert16.PacketCalculus.ArithmeticCore
/-!
# Local formulas of the sum atlas

Source: 04-calculus.tex:93–109,245–268.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

open scoped Classical

/-- Independent jets agree on an open set when the two functions do. -/
private theorem complexIndependentJet_eqOn {d : ℕ}
    (word : List (ComplexDerivativeSlot d))
    {f g : ComplexSpace d → ℂ} {W : Set (ComplexSpace d)}
    (hW : IsOpen W) (hfg : Set.EqOn f g W) {x : ComplexSpace d} (hx : x ∈ W) :
    complexIndependentJet word f x = complexIndependentJet word g x := by
  induction word generalizing x with
  | nil =>
    exact hfg hx
  | cons slot rest ih =>
    rcases slot with ⟨_j, _imaginary⟩
    change fderiv ℝ (complexIndependentJet rest f) x _ =
      fderiv ℝ (complexIndependentJet rest g) x _
    have hfun : Set.EqOn (complexIndependentJet rest f) (complexIndependentJet rest g) W :=
      fun _y hy => ih hy
    have heq := Filter.eventuallyEq_of_mem (hW.mem_nhds hx) hfun
    rw [Filter.EventuallyEq.fderiv_eq heq]

/-- Atomwise agreement on an open set passes to the formula value. -/
private theorem packetFormula_eval_eqOn {C : PacketCore Tag F n b}
    (f : PacketFormula C)
    {v w : PacketAtom C → ComplexSpace (n + k) → ℂ}
    {W : Set (ComplexSpace (n + k))} (hW : IsOpen W)
    (h : ∀ a ∈ f.atoms, Set.EqOn (v a) (w a) W) :
    Set.EqOn (f.eval v) (f.eval w) W := by
  induction f with
  | constant _ =>
    intro _ _
    rfl
  | coordinate _ =>
    intro _ _
    rfl
  | atom a =>
    intro _ hy
    exact h a (List.mem_singleton.mpr rfl) hy
  | add f g ihf ihg =>
    intro y hy
    have hf : ∀ a ∈ f.atoms, Set.EqOn (v a) (w a) W :=
      fun a ha => h a (by simpa [PacketFormula.atoms] using List.mem_append.mpr (Or.inl ha))
    have hg : ∀ a ∈ g.atoms, Set.EqOn (v a) (w a) W :=
      fun a ha => h a (by simpa [PacketFormula.atoms] using List.mem_append.mpr (Or.inr ha))
    change f.eval v y + g.eval v y = f.eval w y + g.eval w y
    rw [ihf hf hy, ihg hg hy]
  | mul f g ihf ihg =>
    intro y hy
    have hf : ∀ a ∈ f.atoms, Set.EqOn (v a) (w a) W :=
      fun a ha => h a (by simpa [PacketFormula.atoms] using List.mem_append.mpr (Or.inl ha))
    have hg : ∀ a ∈ g.atoms, Set.EqOn (v a) (w a) W :=
      fun a ha => h a (by simpa [PacketFormula.atoms] using List.mem_append.mpr (Or.inr ha))
    change f.eval v y * g.eval v y = f.eval w y * g.eval w y
    rw [ihf hf hy, ihg hg hy]
  | inv f ih =>
    intro y hy
    change (f.eval v y)⁻¹ = (f.eval w y)⁻¹
    rw [ih h hy]
  | exp f ih =>
    intro y hy
    change Complex.exp (f.eval v y) = Complex.exp (f.eval w y)
    rw [ih h hy]
  | differentiate slot f ih =>
    intro y hy
    change complexIndependentJet [slot] (f.eval v) y =
      complexIndependentJet [slot] (f.eval w) y
    exact complexIndependentJet_eqOn [slot] hW (ih h) hy

/-- Atomwise agreement preserves regularity at each point of an open set. -/
private theorem packetFormula_regularAt_congr {C : PacketCore Tag F n b}
    (f : PacketFormula C)
    {v w : PacketAtom C → ComplexSpace (n + k) → ℂ}
    {W : Set (ComplexSpace (n + k))} (hW : IsOpen W)
    (h : ∀ a ∈ f.atoms, Set.EqOn (v a) (w a) W) (y : ComplexSpace (n + k))
    (hy : y ∈ W) : f.RegularAt v y ↔ f.RegularAt w y := by
  induction f with
  | constant _ =>
    simp [PacketFormula.RegularAt]
  | coordinate _ =>
    simp [PacketFormula.RegularAt]
  | atom _ =>
    simp [PacketFormula.RegularAt]
  | add f g ihf ihg =>
    have hf : ∀ a ∈ f.atoms, Set.EqOn (v a) (w a) W :=
      fun a ha => h a (by simpa [PacketFormula.atoms] using List.mem_append.mpr (Or.inl ha))
    have hg : ∀ a ∈ g.atoms, Set.EqOn (v a) (w a) W :=
      fun a ha => h a (by simpa [PacketFormula.atoms] using List.mem_append.mpr (Or.inr ha))
    simp only [PacketFormula.RegularAt]
    rw [ihf hf, ihg hg]
  | mul f g ihf ihg =>
    have hf : ∀ a ∈ f.atoms, Set.EqOn (v a) (w a) W :=
      fun a ha => h a (by simpa [PacketFormula.atoms] using List.mem_append.mpr (Or.inl ha))
    have hg : ∀ a ∈ g.atoms, Set.EqOn (v a) (w a) W :=
      fun a ha => h a (by simpa [PacketFormula.atoms] using List.mem_append.mpr (Or.inr ha))
    simp only [PacketFormula.RegularAt]
    rw [ihf hf, ihg hg]
  | inv f ih =>
    have heval : f.eval v y = f.eval w y := packetFormula_eval_eqOn f hW h hy
    simp only [PacketFormula.RegularAt]
    rw [ih h, heval]
  | exp f ih =>
    simp only [PacketFormula.RegularAt]
    exact ih h
  | differentiate _ f ih =>
    simp only [PacketFormula.RegularAt]
    exact ih h

/-- The common-lift sum of two local packet formulas is the sum formula, on the
intersection of the two windows. -/
private theorem liftedAdd_localPacketFormula {C : PacketCore Tag F n b}
    {g₁ g₂ : LiftedFunction Tag (n + k)} {f₁ f₂ : PacketFormula C}
    (hf₁ : LocalPacketFormula C g₁ f₁) (hf₂ : LocalPacketFormula C g₂ f₂) :
    LocalPacketFormula C (liftedAdd g₁ g₂) (PacketFormula.add f₁ f₂) := by
  refine ⟨fun R x hx => ?_⟩
  obtain ⟨hx₁, hx₂⟩ := hx
  obtain ⟨W₁, v₁, hW₁, hxW₁, hsub₁, hreps₁, hreg₁, hval₁⟩ :=
    hf₁.local_formula R.repF x hx₁
  obtain ⟨W₂, v₂, hW₂, hxW₂, hsub₂, hreps₂, hreg₂, hval₂⟩ :=
    hf₂.local_formula R.repG x hx₂
  let W : Set (ComplexSpace (n + k)) := W₁ ∩ W₂
  have hW : IsOpen W := hW₁.inter hW₂
  have hWsub₁ : W ⊆ W₁ := Set.inter_subset_left
  have hWsub₂ : W ⊆ W₂ := Set.inter_subset_right
  let v : PacketAtom C → ComplexSpace (n + k) → ℂ := fun a =>
    if _h : a ∈ f₁.atoms then v₁ a else v₂ a
  have hv₁eq : ∀ a (ha : a ∈ f₁.atoms), v a = v₁ a := by
    intro a ha
    dsimp only [v]
    rw [dite_eq_left ha]
  have hv₂eq : ∀ a (ha : a ∉ f₁.atoms), v a = v₂ a := by
    intro a ha
    dsimp only [v]
    rw [dite_eq_right ha]
  have hagree : ∀ a, a ∈ f₁.atoms → a ∈ f₂.atoms → Set.EqOn (v₁ a) (v₂ a) W := by
    intro a ha₁ ha₂ y hy
    obtain ⟨r₁, htag₁, hdom₁, heq₁⟩ := hreps₁ a ha₁
    obtain ⟨r₂, htag₂, hdom₂, heq₂⟩ := hreps₂ a ha₂
    have htag : a.function.tag r₁ = a.function.tag r₂ := by
      rw [htag₁, htag₂, R.coherentF, R.coherentG]
    have hy₁ : y ∈ W₁ := hy.1
    have hy₂ : y ∈ W₂ := hy.2
    exact (heq₁ hy₁).trans
      ((a.function.overlap r₁ r₂ htag ⟨hdom₁ hy₁, hdom₂ hy₂⟩).trans (heq₂ hy₂).symm)
  have hEq₁ : ∀ a ∈ f₁.atoms, Set.EqOn (v a) (v₁ a) W := by
    intro a ha y _
    exact congrFun (hv₁eq a ha) y
  have hEq₂ : ∀ a ∈ f₂.atoms, Set.EqOn (v a) (v₂ a) W := by
    intro a ha y hy
    by_cases hmem : a ∈ f₁.atoms
    · exact (congrFun (hv₁eq a hmem) y).trans (hagree a hmem ha hy)
    · exact congrFun (hv₂eq a hmem) y
  refine ⟨W, v, hW, ⟨hxW₁, hxW₂⟩, ?_, ?_, ?_, ?_⟩
  · intro y hy
    exact ⟨hsub₁ (hWsub₁ hy), hsub₂ (hWsub₂ hy)⟩
  · intro a ha
    have ha' : a ∈ f₁.atoms ∨ a ∈ f₂.atoms := by
      simpa [PacketFormula.atoms, List.mem_append] using ha
    rcases ha' with ha | ha
    · obtain ⟨r₁, htag₁, hdom₁, heq₁⟩ := hreps₁ a ha
      refine ⟨r₁, ?_, ?_, ?_⟩
      · rw [htag₁, R.coherentF]
        rfl
      · exact fun y hy => hdom₁ (hWsub₁ hy)
      · intro y hy
        rw [hv₁eq a ha]
        exact heq₁ (hWsub₁ hy)
    · obtain ⟨r₂, htag₂, hdom₂, heq₂⟩ := hreps₂ a ha
      refine ⟨r₂, ?_, ?_, ?_⟩
      · rw [htag₂, R.coherentG]
        rfl
      · exact fun y hy => hdom₂ (hWsub₂ hy)
      · intro y hy
        have hv : v a y = v₂ a y := by
          by_cases hmem : a ∈ f₁.atoms
          · exact (congrFun (hv₁eq a hmem) y).trans (hagree a hmem ha hy)
          · exact congrFun (hv₂eq a hmem) y
        rw [hv]
        exact heq₂ (hWsub₂ hy)
  · intro y hy
    have hregv₁ : f₁.RegularAt v y :=
      (packetFormula_regularAt_congr f₁ hW hEq₁ y hy).mpr (hreg₁ y (hWsub₁ hy))
    have hregv₂ : f₂.RegularAt v y :=
      (packetFormula_regularAt_congr f₂ hW hEq₂ y hy).mpr (hreg₂ y (hWsub₂ hy))
    exact ⟨hregv₁, hregv₂⟩
  · intro y hy
    have he₁ : f₁.eval v y = f₁.eval v₁ y := packetFormula_eval_eqOn f₁ hW hEq₁ hy
    have he₂ : f₂.eval v y = f₂.eval v₂ y := packetFormula_eval_eqOn f₂ hW hEq₂ hy
    calc (liftedAdd g₁ g₂).value R y
        = g₁.value R.repF y + g₂.value R.repG y := rfl
      _ = f₁.eval v₁ y + f₂.eval v₂ y := by
        rw [hval₁ (hWsub₁ hy), hval₂ (hWsub₂ hy)]
      _ = f₁.eval v y + f₂.eval v y := by rw [← he₁, ← he₂]
      _ = (PacketFormula.add f₁ f₂).eval v y := rfl

/- Proof sketch. By `sumAtlas_spec` every raw is `liftedAdd` of two raws at one common lift.
Take the sum formula of the summand formulas (`h₁`, `h₂`, at the same non-terminal label;
compare `productAtlas_formula`); at a
representative (an `AddRep`), the local formula windows of the two summand representatives (same
tag) intersect to an open window on which the value is the formula's value. -/
/-- Every non-terminal raw of the sum atlas is a local packet formula.
Source: 04-calculus.tex:93–109,245–268. -/
theorem sumAtlas_formula {C : PacketCore Tag F n b} {V₁ V₂ : PacketAtlas Tag F n b}
    (h₁ : ∀ sign α, α.1.val ≠ m → ∃ f : PacketFormula C, LocalPacketFormula C (V₁.raw sign α) f)
    (h₂ : ∀ sign α, α.1.val ≠ m → ∃ f : PacketFormula C, LocalPacketFormula C (V₂.raw sign α) f) :
    ∀ sign α, α.1.val ≠ m → ∃ f : PacketFormula C, LocalPacketFormula C ((sumAtlas V₁ V₂).raw sign α) f := by
  intro sign α hα
  obtain ⟨f₁, hf₁⟩ := h₁ sign α hα
  obtain ⟨f₂, hf₂⟩ := h₂ sign α hα
  refine ⟨PacketFormula.add f₁ f₂, ?_⟩
  have hraw : (sumAtlas V₁ V₂).raw sign α =
      liftedAdd (V₁.raw sign α) (V₂.raw sign α) :=
    (sumAtlas_spec V₁ V₂).2 sign α
  simpa [hraw] using liftedAdd_localPacketFormula hf₁ hf₂

end Hilbert16.OwningSymbols
