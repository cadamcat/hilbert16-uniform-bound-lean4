import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.NormalTails
import Hilbert16.OwningSymbols.ProductAtlasDef
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.RawProductTree
/-!
# Local formulas of product raws

Source: 04-calculus.tex:93–109,245–268.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open Set Filter
open scoped Topology
open Classical

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem jet_eventuallyEq {N : ℕ} {f g : ComplexSpace N → ℂ} {x : ComplexSpace N}
    (h : f =ᶠ[𝓝 x] g) (word : List (ComplexDerivativeSlot N)) :
    complexIndependentJet word f =ᶠ[𝓝 x] complexIndependentJet word g := by
  induction word with
  | nil => exact h
  | cons _ rest ih =>
    filter_upwards [ih.fderiv (𝕜 := ℝ)] with y hy
    simp only [complexIndependentJet, hy]

/-- Atomwise agreement on an open window passes to the formula and to regularity. -/
private theorem formulaOn_eq {C : PacketCore Tag F n b} (f : PacketFormula C)
    {v v' : PacketAtom C → ComplexSpace (n + k) → ℂ}
    {W : Set (ComplexSpace (n + k))} (hW : IsOpen W)
    (hatoms : ∀ a ∈ f.atoms, EqOn (v a) (v' a) W) :
    EqOn (f.eval v) (f.eval v') W ∧
      ∀ x ∈ W, f.RegularAt v x ↔ f.RegularAt v' x := by
  induction f with
  | constant _ =>
    exact ⟨fun _ _ => rfl, fun _ _ => by simp [PacketFormula.RegularAt]⟩
  | coordinate _ =>
    exact ⟨fun _ _ => rfl, fun _ _ => by simp [PacketFormula.RegularAt]⟩
  | atom a =>
    exact ⟨fun y hy => hatoms a (List.mem_singleton.mpr rfl) hy,
      fun _ _ => by simp [PacketFormula.RegularAt]⟩
  | add f g ihf ihg =>
    have hf : ∀ a ∈ f.atoms, EqOn (v a) (v' a) W :=
      fun a ha => hatoms a (by simpa [PacketFormula.atoms] using List.mem_append.mpr (Or.inl ha))
    have hg : ∀ a ∈ g.atoms, EqOn (v a) (v' a) W :=
      fun a ha => hatoms a (by simpa [PacketFormula.atoms] using List.mem_append.mpr (Or.inr ha))
    obtain ⟨hef, hrf⟩ := ihf hf
    obtain ⟨heg, hrg⟩ := ihg hg
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · change f.eval v y + g.eval v y = f.eval v' y + g.eval v' y
      rw [hef hy, heg hy]
    · change (f.RegularAt v y ∧ g.RegularAt v y) ↔
        (f.RegularAt v' y ∧ g.RegularAt v' y)
      rw [hrf y hy, hrg y hy]
  | mul f g ihf ihg =>
    have hf : ∀ a ∈ f.atoms, EqOn (v a) (v' a) W :=
      fun a ha => hatoms a (by simpa [PacketFormula.atoms] using List.mem_append.mpr (Or.inl ha))
    have hg : ∀ a ∈ g.atoms, EqOn (v a) (v' a) W :=
      fun a ha => hatoms a (by simpa [PacketFormula.atoms] using List.mem_append.mpr (Or.inr ha))
    obtain ⟨hef, hrf⟩ := ihf hf
    obtain ⟨heg, hrg⟩ := ihg hg
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · change f.eval v y * g.eval v y = f.eval v' y * g.eval v' y
      rw [hef hy, heg hy]
    · change (f.RegularAt v y ∧ g.RegularAt v y) ↔
        (f.RegularAt v' y ∧ g.RegularAt v' y)
      rw [hrf y hy, hrg y hy]
  | inv f ih =>
    obtain ⟨he, hr⟩ := ih hatoms
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · change (f.eval v y)⁻¹ = (f.eval v' y)⁻¹
      rw [he hy]
    · change (f.RegularAt v y ∧ f.eval v y ≠ 0) ↔
        (f.RegularAt v' y ∧ f.eval v' y ≠ 0)
      rw [hr y hy, he hy]
  | exp f ih =>
    obtain ⟨he, hr⟩ := ih hatoms
    refine ⟨fun y hy => ?_, fun y hy => hr y hy⟩
    · change Complex.exp (f.eval v y) = Complex.exp (f.eval v' y)
      rw [he hy]
  | differentiate slot f ih =>
    obtain ⟨he, hr⟩ := ih hatoms
    refine ⟨fun y hy => ?_, fun y hy => hr y hy⟩
    · change complexIndependentJet [slot] (f.eval v) y =
        complexIndependentJet [slot] (f.eval v') y
      have hnear : f.eval v =ᶠ[𝓝 y] f.eval v' := by
        filter_upwards [hW.mem_nhds hy] with _ hx
        exact he hx
      exact (jet_eventuallyEq hnear [slot]).self_of_nhds

private theorem sum_eval_eq {C : PacketCore Tag F n b} (fs : List (PacketFormula C))
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).eval v x = (fs.map (fun f => f.eval v x)).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simpa [PacketFormula.sum, PacketFormula.eval] using congrArg (f.eval v x + ·) ih

private theorem sum_regular_iff {C : PacketCore Tag F n b} (fs : List (PacketFormula C))
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).RegularAt v x ↔ ∀ f ∈ fs, f.RegularAt v x := by
  induction fs with
  | nil =>
    constructor
    · intro _ _ hf
      nomatch hf
    · intro _
      trivial
  | cons f fs ih =>
    rw [show (PacketFormula.sum (f :: fs)).RegularAt v x =
      (f.RegularAt v x ∧ (PacketFormula.sum fs).RegularAt v x) from rfl, ih]
    constructor
    · rintro ⟨hf, hfs⟩ g hg
      obtain rfl | hg := List.mem_cons.mp hg
      · exact hf
      · exact hfs g hg
    · intro h
      refine ⟨h f List.mem_cons_self, ?_⟩
      intro g hg
      exact h g (List.mem_cons_of_mem f hg)

private theorem sum_atoms_iff {C : PacketCore Tag F n b} (fs : List (PacketFormula C))
    {a : PacketAtom C} :
    a ∈ (PacketFormula.sum fs).atoms ↔ ∃ f ∈ fs, a ∈ f.atoms := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.atoms]
  | cons f fs ih =>
    rw [show (PacketFormula.sum (f :: fs)).atoms =
      f.atoms ++ (PacketFormula.sum fs).atoms from rfl]
    simp only [List.mem_append, ih, List.mem_cons]
    constructor
    · rintro (ha | ⟨g, hg, hga⟩)
      · exact ⟨f, Or.inl rfl, ha⟩
      · exact ⟨g, Or.inr hg, hga⟩
    · rintro ⟨g, hg, hga⟩
      rcases hg with rfl | hg
      · exact Or.inl hga
      · exact Or.inr ⟨g, hg, hga⟩

/-- Two atom values that match representatives of one common tag agree on the window. -/
private theorem eqOn_common_lift {C : PacketCore Tag F n b} {a : PacketAtom C} {t : Tag}
    {φ ψ : ComplexSpace (n + k) → ℂ} {W : Set (ComplexSpace (n + k))}
    (hφ : ∃ r : a.function.Representative,
      a.function.tag r = t ∧ W ⊆ a.function.domain r ∧ EqOn φ (a.function.value r) W)
    (hψ : ∃ s : a.function.Representative,
      a.function.tag s = t ∧ W ⊆ a.function.domain s ∧ EqOn ψ (a.function.value s) W) :
    EqOn φ ψ W := by
  obtain ⟨r, htr, hWr, hφr⟩ := hφ
  obtain ⟨s, hts, hWs, hψs⟩ := hψ
  intro y hy
  rw [hφr hy, hψs hy]
  exact a.function.overlap r s (htr.trans hts.symm) ⟨hWr hy, hWs hy⟩

/-- On the intersection of the factor windows, the product formula is the product of the values. -/
private theorem mul_on_intersection {C : PacketCore Tag F n b}
    {f g : PacketFormula C} {t : Tag}
    {vf vg : PacketAtom C → ComplexSpace (n + k) → ℂ}
    {Wf Wg : Set (ComplexSpace (n + k))}
    (hWf : IsOpen Wf) (hWg : IsOpen Wg)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (hv : ∀ a, v a = if a ∈ f.atoms then vf a else vg a)
    (hatomsf : ∀ a ∈ f.atoms, ∃ r : a.function.Representative,
      a.function.tag r = t ∧ Wf ⊆ a.function.domain r ∧ EqOn (vf a) (a.function.value r) Wf)
    (hatomsg : ∀ a ∈ g.atoms, ∃ r : a.function.Representative,
      a.function.tag r = t ∧ Wg ⊆ a.function.domain r ∧ EqOn (vg a) (a.function.value r) Wg)
    (hregf : ∀ y ∈ Wf, f.RegularAt vf y)
    (hregg : ∀ y ∈ Wg, g.RegularAt vg y)
    {leftValue rightValue : ComplexSpace (n + k) → ℂ}
    (heqL : EqOn leftValue (f.eval vf) Wf)
    (heqR : EqOn rightValue (g.eval vg) Wg) :
    (∀ y ∈ Wf ∩ Wg, (f.mul g).eval v y = leftValue y * rightValue y) ∧
      (∀ y ∈ Wf ∩ Wg, (f.mul g).RegularAt v y) ∧
      (∀ a ∈ (f.mul g).atoms, ∃ r : a.function.Representative,
        a.function.tag r = t ∧ Wf ∩ Wg ⊆ a.function.domain r ∧
          EqOn (v a) (a.function.value r) (Wf ∩ Wg)) := by
  let W := Wf ∩ Wg
  have hW : IsOpen W := hWf.inter hWg
  have hvf : ∀ a ∈ f.atoms, EqOn (v a) (vf a) W := by
    intro a ha y hy
    rw [hv a, ite_eq_left ha]
  have hvg : ∀ a ∈ g.atoms, EqOn (v a) (vg a) W := by
    intro a ha y hy
    by_cases haF : a ∈ f.atoms
    · rw [hv a, ite_eq_left haF]
      obtain ⟨rF, htagF, hsubF, heqF⟩ := hatomsf a haF
      obtain ⟨rG, htagG, hsubG, heqG⟩ := hatomsg a ha
      rw [heqF hy.1, heqG hy.2]
      exact a.function.overlap rF rG (htagF.trans htagG.symm) ⟨hsubF hy.1, hsubG hy.2⟩
    · rw [hv a, ite_eq_right haF]
  obtain ⟨hef, hrf⟩ := formulaOn_eq f hW hvf
  obtain ⟨heg, hrg⟩ := formulaOn_eq g hW hvg
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    change f.eval v y * g.eval v y = leftValue y * rightValue y
    rw [hef hy, heg hy, ← heqL hy.1, ← heqR hy.2]
  · intro y hy
    change f.RegularAt v y ∧ g.RegularAt v y
    exact ⟨(hrf y hy).mpr (hregf y hy.1), (hrg y hy).mpr (hregg y hy.2)⟩
  · intro a ha
    have ha' : a ∈ f.atoms ∨ a ∈ g.atoms := by
      simpa [PacketFormula.atoms, List.mem_append] using ha
    rcases ha' with ha | ha
    · obtain ⟨r', htag, hsub, heq⟩ := hatomsf a ha
      refine ⟨r', htag, fun y hy => hsub hy.1, fun y hy => ?_⟩
      rw [hv a, ite_eq_left ha]
      exact heq hy.1
    · by_cases haF : a ∈ f.atoms
      · obtain ⟨r', htag, hsub, heq⟩ := hatomsf a haF
        refine ⟨r', htag, fun y hy => hsub hy.1, fun y hy => ?_⟩
        rw [hv a, ite_eq_left haF]
        exact heq hy.1
      · obtain ⟨r', htag, hsub, heq⟩ := hatomsg a ha
        refine ⟨r', htag, fun y hy => hsub hy.2, fun y hy => ?_⟩
        rw [hv a, ite_eq_right haF]
        exact heq hy.2

private theorem liftedMul_local_formula {C : PacketCore Tag F n b}
    {G H : LiftedFunction Tag (n + k)} {f g : PacketFormula C}
    (hf : LocalPacketFormula C G f) (hg : LocalPacketFormula C H g) :
    LocalPacketFormula C (liftedMul G H) (f.mul g) where
  local_formula := by
    intro r x hx
    obtain ⟨Wf, vf, hWf, hxf, hWsubf, hatomsf, hregf, heqf⟩ :=
      hf.local_formula r.repF x hx.1
    obtain ⟨Wg, vg, hWg, hxg, hWsubg, hatomsg, hregg, heqg⟩ :=
      hg.local_formula r.repG x hx.2
    let W := Wf ∩ Wg
    let v : PacketAtom C → ComplexSpace (n + k) → ℂ :=
      fun a => if a ∈ f.atoms then vf a else vg a
    have hmul := mul_on_intersection (f := f) (g := g) (t := r.lift)
      (vf := vf) (vg := vg) (Wf := Wf) (Wg := Wg)
      hWf hWg v (fun _ => rfl)
      (hatomsf := by
        intro a ha
        obtain ⟨r', htag, hsub, heq⟩ := hatomsf a ha
        exact ⟨r', htag.trans r.coherentF, hsub, heq⟩)
      (hatomsg := by
        intro a ha
        obtain ⟨r', htag, hsub, heq⟩ := hatomsg a ha
        exact ⟨r', htag.trans r.coherentG, hsub, heq⟩)
      hregf hregg heqf heqg
    refine ⟨W, v, hWf.inter hWg, ⟨hxf, hxg⟩, ?_, ?_, ?_, ?_⟩
    · intro y hy
      exact ⟨hWsubf hy.1, hWsubg hy.2⟩
    · intro a ha
      obtain ⟨r', htag, hsub, heq⟩ := hmul.2.2 a ha
      exact ⟨r', htag, hsub, heq⟩
    · exact hmul.2.1
    · intro y hy
      rw [show (liftedMul G H).value r y = G.value r.repF y * H.value r.repG y from rfl]
      exact (hmul.1 y hy).symm

private theorem rawProduct_local_formula {C : PacketCore Tag F n b}
    {V₁ V₂ : PacketAtlas Tag F n b} (sign : Bool) (d : Fin (m + 1)) (μ : Space d.val)
    (h₁ : ∀ ν : Space d.val, ∃ f : PacketFormula C, LocalPacketFormula C (V₁.raw sign ⟨d, ν⟩) f)
    (h₂ : ∀ ν : Space d.val, ∃ f : PacketFormula C, LocalPacketFormula C (V₂.raw sign ⟨d, ν⟩) f) :
    ∃ f : PacketFormula C, LocalPacketFormula C
      (liftedRawProduct V₁.coefficientFamily V₂.coefficientFamily sign d μ) f := by
  let A := V₁.coefficientFamily
  let B := V₂.coefficientFamily
  let ι := RawProductIndex A B sign d μ
  let leftF (p : ι) : PacketFormula C := (h₁ p.val.1).choose
  let rightF (p : ι) : PacketFormula C := (h₂ p.val.2).choose
  let term (p : ι) : PacketFormula C := (leftF p).mul (rightF p)
  let formulas : List (PacketFormula C) := (Finset.univ : Finset ι).toList.map term
  refine ⟨PacketFormula.sum formulas, ⟨?_⟩⟩
  intro R x hx
  have hxP := (R.mem_domain x).mp hx
  choose Wl vl hWl hxl hsubl hatomsl hregl heql using fun p : ι =>
    ((h₁ p.val.1).choose_spec).local_formula (R.left p) x (hxP p).1
  choose Wr vr hWr hxr hsubr hatomsr hregr heqr using fun p : ι =>
    ((h₂ p.val.2).choose_spec).local_formula (R.right p) x (hxP p).2
  let W : Set (ComplexSpace (n + k)) := (⋂ p : ι, Wl p) ∩ ⋂ p : ι, Wr p
  have hW : IsOpen W :=
    (isOpen_iInter_of_finite hWl).inter (isOpen_iInter_of_finite hWr)
  have hxW : x ∈ W := ⟨mem_iInter.mpr hxl, mem_iInter.mpr hxr⟩
  have hWsub : W ⊆ (liftedRawProduct A B sign d μ).domain R := by
    intro y hy
    exact (R.mem_domain y).mpr (fun p =>
      ⟨hsubl p (mem_iInter.mp hy.1 p), hsubr p (mem_iInter.mp hy.2 p)⟩)
  let vAt (p : ι) (a : PacketAtom C) : ComplexSpace (n + k) → ℂ :=
    if a ∈ (leftF p).atoms then vl p a else vr p a
  have hmul (p : ι) :=
    mul_on_intersection (f := leftF p) (g := rightF p) (t := R.lift)
      (vf := vl p) (vg := vr p) (Wf := Wl p) (Wg := Wr p)
      (hWl p) (hWr p) (vAt p) (fun _ => rfl)
      (hatomsf := by
        intro a ha
        obtain ⟨r', htag, hsub, heq⟩ := hatomsl p a ha
        exact ⟨r', htag.trans (R.left_lift p), hsub, heq⟩)
      (hatomsg := by
        intro a ha
        obtain ⟨r', htag, hsub, heq⟩ := hatomsr p a ha
        exact ⟨r', htag.trans (R.right_lift p), hsub, heq⟩)
      (hregl p) (hregr p) (heql p) (heqr p)
  let v (a : PacketAtom C) : ComplexSpace (n + k) → ℂ :=
    fun y => if h : ∃ q : ι, a ∈ (term q).atoms then vAt (Classical.choose h) a y else 0
  have v_eq (a : PacketAtom C) (h : ∃ q : ι, a ∈ (term q).atoms) (y : ComplexSpace (n + k)) :
      v a y = vAt (Classical.choose h) a y := by
    simp [v, dite_eq_left h]
  have inW (p : ι) {y : ComplexSpace (n + k)} (hy : y ∈ W) : y ∈ Wl p ∩ Wr p :=
    ⟨mem_iInter.mp hy.1 p, mem_iInter.mp hy.2 p⟩
  have rep_vAt (p : ι) (a : PacketAtom C) (ha : a ∈ (term p).atoms) :
      ∃ r : a.function.Representative, a.function.tag r = R.lift ∧
        W ⊆ a.function.domain r ∧ EqOn (vAt p a) (a.function.value r) W := by
    obtain ⟨r, htag, hsub, heq⟩ := (hmul p).2.2 a ha
    refine ⟨r, htag, ?_, ?_⟩
    · intro y hy
      exact hsub (inW p hy)
    · intro y hy
      exact heq (inW p hy)
  have v_agrees (p : ι) (a : PacketAtom C) (ha : a ∈ (term p).atoms) :
      EqOn (v a) (vAt p a) W := by
    intro y hy
    have h : ∃ q : ι, a ∈ (term q).atoms := ⟨p, ha⟩
    rw [v_eq a h y]
    exact eqOn_common_lift (rep_vAt (Classical.choose h) a (Classical.choose_spec h))
      (rep_vAt p a ha) hy
  have term_eval (p : ι) {y : ComplexSpace (n + k)} (hy : y ∈ W) :
      (term p).eval v y =
        (A.raw sign ⟨d, p.val.1⟩).value (R.left p) y *
          (B.raw sign ⟨d, p.val.2⟩).value (R.right p) y := by
    have hEq := (formulaOn_eq (term p) hW (fun a ha => v_agrees p a ha)).1 hy
    rw [hEq]
    exact (hmul p).1 y (inW p hy)
  refine ⟨W, v, hW, hxW, hWsub, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨fml, hfml, ha⟩ := (sum_atoms_iff formulas).mp ha
    obtain ⟨p, _, rfl⟩ := by simpa [formulas, List.mem_map] using hfml
    have h : ∃ q : ι, a ∈ (term q).atoms := ⟨p, ha⟩
    obtain ⟨r, htag, hsub, heq⟩ := rep_vAt (Classical.choose h) a (Classical.choose_spec h)
    refine ⟨r, htag, hsub, ?_⟩
    intro y hy
    rw [v_eq a h y]
    exact heq hy
  · intro y hy
    rw [sum_regular_iff]
    intro fml hfml
    obtain ⟨p, _, rfl⟩ := by simpa [formulas, List.mem_map] using hfml
    have hiff := (formulaOn_eq (term p) hW (fun a ha => v_agrees p a ha)).2 y hy
    exact hiff.mpr ((hmul p).2.1 y (inW p hy))
  · intro y hy
    have hraw : (liftedRawProduct A B sign d μ).value R y =
        ∑ p : ι, (A.raw sign ⟨d, p.val.1⟩).value (R.left p) y *
          (B.raw sign ⟨d, p.val.2⟩).value (R.right p) y := rfl
    have hlist : (formulas.map (fun fml => fml.eval v y)).sum = ∑ p : ι, (term p).eval v y := by
      have hmap : formulas.map (fun fml => fml.eval v y) =
          (Finset.univ : Finset ι).toList.map (fun p => (term p).eval v y) := by
        simp only [formulas, List.map_map]
        rfl
      rw [hmap, Finset.sum_map_toList]
    rw [hraw, sum_eval_eq formulas v y, hlist]
    refine Finset.sum_congr rfl ?_
    intro p _
    exact (term_eval p hy).symm

/- Proof sketch. By `productAtlas_spec` a product raw is `liftedMul` of two raws or
`liftedRawProduct`, a finite sum over the fiber of products of raws at one common lift.
Take the formula `PacketFormula.sum` of the `PacketFormula.mul` of the factor formulas
(`h₁`, `h₂`, at labels of the same non-terminal level); at a representative, the local formula windows of the factors (at the same
tag) intersect to an open window on which the value is the formula's value
(`RegularAt` is the conjunction of the factors'). -/
/-- Every non-terminal raw of the product atlas is a local packet formula.
Source: 04-calculus.tex:93–109,245–268. -/
theorem productAtlas_formula {C : PacketCore Tag F n b} {p : Fin m} {π π' : Space p.val}
    {V₁ V₂ : PacketAtlas Tag F n b} (hN₁ : NormalAtlas p π V₁) (hN₂ : NormalAtlas p π' V₂)
    (h₁ : ∀ sign α, α.1.val ≠ m → ∃ f : PacketFormula C, LocalPacketFormula C (V₁.raw sign α) f)
    (h₂ : ∀ sign α, α.1.val ≠ m → ∃ f : PacketFormula C, LocalPacketFormula C (V₂.raw sign α) f) :
    ∀ sign α, α.1.val ≠ m → ∃ f : PacketFormula C, LocalPacketFormula C ((productAtlas hN₁ hN₂).raw sign α) f := by
  intro sign α hm
  obtain ⟨_, hroot, hother⟩ := productAtlas_spec hN₁ hN₂
  have hp : (p.castSucc : Fin (m + 1)).val ≠ m := Nat.ne_of_lt p.isLt
  by_cases hα : α = ⟨p.castSucc, π + π'⟩
  · obtain ⟨f, hf⟩ := h₁ sign ⟨p.castSucc, π⟩ hp
    obtain ⟨g, hg⟩ := h₂ sign ⟨p.castSucc, π'⟩ hp
    refine ⟨f.mul g, ?_⟩
    rw [hα, hroot sign]
    exact liftedMul_local_formula hf hg
  · rw [hother sign α.1 α.2 hα]
    exact rawProduct_local_formula sign α.1 α.2 (fun ν => h₁ sign ⟨α.1, ν⟩ hm)
      (fun ν => h₂ sign ⟨α.1, ν⟩ hm)

end Hilbert16.OwningSymbols
