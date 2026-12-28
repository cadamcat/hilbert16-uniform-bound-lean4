import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.DerivAtlasDef
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.Pending.DerivAtlas
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.FiniteChildIsolation.PieceFormula
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Local formulas of derivative raws

Source: 04-calculus.tex:93–109,356–402.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set Filter
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section

variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
  {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π g)
  (slot : ComplexDerivativeSlot (n + k))
  (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)

/-- Independent jets agree at a point of an open set on which the functions agree. -/
private lemma complexJet_eqOn {d : ℕ} (word : List (ComplexDerivativeSlot d))
    {f g : ComplexSpace d → ℂ} {W : Set (ComplexSpace d)} (hW : IsOpen W)
    (hfg : EqOn f g W) {x : ComplexSpace d} (hx : x ∈ W) :
    complexIndependentJet word f x = complexIndependentJet word g x := by
  induction word generalizing x with
  | nil => exact hfg hx
  | cons slot rest ih =>
    rcases slot with ⟨j, imaginary⟩
    have hfun : EqOn (complexIndependentJet rest f) (complexIndependentJet rest g) W :=
      fun y hy => ih hy
    have heq : Filter.EventuallyEq (nhds x) (complexIndependentJet rest f)
        (complexIndependentJet rest g) :=
      eventuallyEq_of_mem (hW.mem_nhds hx) hfun
    change fderiv ℝ (complexIndependentJet rest f) x
        (Pi.single j (if imaginary then Complex.I else 1)) =
      fderiv ℝ (complexIndependentJet rest g) x
        (Pi.single j (if imaginary then Complex.I else 1))
    rw [heq.fderiv_eq]

/-- Values of a formula depend only on its atoms, on an open window. -/
private lemma packetFormula_eval_congr
    {v v' : PacketAtom C → ComplexSpace (n + k) → ℂ}
    {W : Set (ComplexSpace (n + k))} (hW : IsOpen W) :
    (f : PacketFormula C) → (∀ a ∈ f.atoms, EqOn (v a) (v' a) W) →
      EqOn (f.eval v) (f.eval v') W
  | .constant _, _, _, _ => rfl
  | .coordinate _, _, _, _ => rfl
  | .atom a, h, _, hx => h a (List.mem_singleton_self a) hx
  | .add f g, h, x, hx => by
      rw [show (PacketFormula.add f g).eval v x = f.eval v x + g.eval v x from rfl,
        show (PacketFormula.add f g).eval v' x = f.eval v' x + g.eval v' x from rfl,
        packetFormula_eval_congr hW f (fun a ha => h a (List.mem_append_left g.atoms ha)) hx,
        packetFormula_eval_congr hW g (fun a ha => h a (List.mem_append_right f.atoms ha)) hx]
  | .mul f g, h, x, hx => by
      rw [show (PacketFormula.mul f g).eval v x = f.eval v x * g.eval v x from rfl,
        show (PacketFormula.mul f g).eval v' x = f.eval v' x * g.eval v' x from rfl,
        packetFormula_eval_congr hW f (fun a ha => h a (List.mem_append_left g.atoms ha)) hx,
        packetFormula_eval_congr hW g (fun a ha => h a (List.mem_append_right f.atoms ha)) hx]
  | .inv f, h, x, hx => by
      have h' : ∀ a ∈ f.atoms, EqOn (v a) (v' a) W := fun a ha => h a ha
      rw [show (PacketFormula.inv f).eval v x = (f.eval v x)⁻¹ from rfl,
        show (PacketFormula.inv f).eval v' x = (f.eval v' x)⁻¹ from rfl,
        packetFormula_eval_congr hW f h' hx]
  | .exp f, h, x, hx => by
      have h' : ∀ a ∈ f.atoms, EqOn (v a) (v' a) W := fun a ha => h a ha
      rw [show (PacketFormula.exp f).eval v x = Complex.exp (f.eval v x) from rfl,
        show (PacketFormula.exp f).eval v' x = Complex.exp (f.eval v' x) from rfl,
        packetFormula_eval_congr hW f h' hx]
  | .differentiate slot f, h, x, hx => by
      have h' : ∀ a ∈ f.atoms, EqOn (v a) (v' a) W := fun a ha => h a ha
      have hsub : EqOn (f.eval v) (f.eval v') W := packetFormula_eval_congr hW f h'
      simpa [PacketFormula.eval] using complexJet_eqOn [slot] hW hsub hx
termination_by f => f

/-- Regularity of a formula depends only on its atoms, on an open window. -/
private lemma packetFormula_regular_congr
    {v v' : PacketAtom C → ComplexSpace (n + k) → ℂ}
    {W : Set (ComplexSpace (n + k))} (hW : IsOpen W)
    {x : ComplexSpace (n + k)} (hx : x ∈ W) :
    (f : PacketFormula C) → (∀ a ∈ f.atoms, EqOn (v a) (v' a) W) →
      (f.RegularAt v x ↔ f.RegularAt v' x)
  | .constant _, _ => by simp [PacketFormula.RegularAt]
  | .coordinate _, _ => by simp [PacketFormula.RegularAt]
  | .atom _, _ => by simp [PacketFormula.RegularAt]
  | .add f g, h => by
      simp only [PacketFormula.RegularAt]
      rw [packetFormula_regular_congr hW hx f
          (fun a ha => h a (List.mem_append_left g.atoms ha)),
        packetFormula_regular_congr hW hx g
          (fun a ha => h a (List.mem_append_right f.atoms ha))]
  | .mul f g, h => by
      simp only [PacketFormula.RegularAt]
      rw [packetFormula_regular_congr hW hx f
          (fun a ha => h a (List.mem_append_left g.atoms ha)),
        packetFormula_regular_congr hW hx g
          (fun a ha => h a (List.mem_append_right f.atoms ha))]
  | .inv f, h => by
      have h' : ∀ a ∈ f.atoms, EqOn (v a) (v' a) W := fun a ha => h a ha
      simp only [PacketFormula.RegularAt]
      rw [packetFormula_regular_congr hW hx f h', packetFormula_eval_congr hW f h' hx]
  | .exp f, h => by
      have h' : ∀ a ∈ f.atoms, EqOn (v a) (v' a) W := fun a ha => h a ha
      simpa [PacketFormula.RegularAt] using packetFormula_regular_congr hW hx f h'
  | .differentiate _ f, h => by
      have h' : ∀ a ∈ f.atoms, EqOn (v a) (v' a) W := fun a ha => h a ha
      simpa [PacketFormula.RegularAt] using packetFormula_regular_congr hW hx f h'
termination_by f => f

/-- The value of a sum formula is the sum of the values. -/
private lemma packetFormula_sum_eval (fs : List (PacketFormula C))
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).eval v x = (fs.map (fun f => f.eval v x)).sum := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.eval]
  | cons f fs ih =>
    rw [show PacketFormula.sum (f :: fs) = .add f (PacketFormula.sum fs) from rfl]
    simp only [PacketFormula.eval, List.map_cons, List.sum_cons]
    rw [ih]

/-- A sum is regular when every summand is. -/
private lemma packetFormula_sum_regular (fs : List (PacketFormula C))
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) {x : ComplexSpace (n + k)}
    (h : ∀ f ∈ fs, f.RegularAt v x) : (PacketFormula.sum fs).RegularAt v x := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.RegularAt]
  | cons f fs ih =>
    rw [show PacketFormula.sum (f :: fs) = .add f (PacketFormula.sum fs) from rfl]
    exact ⟨h f List.mem_cons_self,
      ih (fun g hg => h g (List.mem_cons_of_mem f hg))⟩

/-- Atoms of a sum are the atoms of the summands. -/
private lemma mem_atoms_sum (fs : List (PacketFormula C)) (a : PacketAtom C) :
    a ∈ (PacketFormula.sum fs).atoms ↔ ∃ f, f ∈ fs ∧ a ∈ f.atoms := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.atoms]
  | cons f fs ih =>
    rw [show PacketFormula.sum (f :: fs) = .add f (PacketFormula.sum fs) from rfl]
    simp only [PacketFormula.atoms, List.mem_append, List.mem_cons, ih]
    constructor
    · rintro (ha | ⟨g, hg, ha⟩)
      · exact ⟨f, Or.inl rfl, ha⟩
      · exact ⟨g, Or.inr hg, ha⟩
    · rintro ⟨g, hg, ha⟩
      rcases hg with rfl | hg
      · exact Or.inl ha
      · exact Or.inr ⟨g, hg, ha⟩

/-- The sum of a list indexed by a finite type equals the sum over that type. -/
private lemma univ_list_sum {ι : Type} [Fintype ι] (term : ι → ℂ) :
    ((Finset.univ : Finset ι).toList.map term).sum = ∑ i : ι, term i := by
  rw [Finset.toList]
  change ((Finset.univ : Finset ι).val.toList.map term).sum = (Finset.univ.val.map term).sum
  exact Multiset.sum_map_toList _ _

/-- Transport a local packet formula along an identity of lifted functions. -/
private lemma localPacketFormula_congr {g g' : LiftedFunction Tag (n + k)} (h : g = g')
    {f : PacketFormula C} (hf : LocalPacketFormula C g' f) : LocalPacketFormula C g f := by
  cases h
  exact hf

/-- A constant lifted function is the constant formula. -/
private lemma localPacketFormula_const (c : ℂ) :
    LocalPacketFormula C (liftedConstant Tag (n + k) c) (.constant c) := by
  refine ⟨fun _ _ _ => ?_⟩
  refine ⟨Set.univ, fun _ _ => c, isOpen_univ, trivial, fun _ h => h, ?_, ?_, ?_⟩
  · intro a ha
    simp only [PacketFormula.atoms, List.not_mem_nil] at ha
  · intro _ _
    simp [PacketFormula.RegularAt]
  · intro _ _
    simp [PacketFormula.eval, liftedConstant]

/-- One local window of a formula at a representative. -/
private structure LocalWindow {g : LiftedFunction Tag (n + k)} (f : PacketFormula C)
    (r : g.Representative) (x : ComplexSpace (n + k)) where
  W : Set (ComplexSpace (n + k))
  v : PacketAtom C → ComplexSpace (n + k) → ℂ
  open_W : IsOpen W
  mem_x : x ∈ W
  sub_dom : W ⊆ g.domain r
  atom_rep : ∀ a ∈ f.atoms, ∃ r' : a.function.Representative,
    a.function.tag r' = g.tag r ∧ W ⊆ a.function.domain r' ∧
      EqOn (v a) (a.function.value r') W
  regular : ∀ y ∈ W, f.RegularAt v y
  agrees : EqOn (g.value r) (f.eval v) W

private lemma localWindow_of {g : LiftedFunction Tag (n + k)} {f : PacketFormula C}
    (hf : LocalPacketFormula C g f) {r : g.Representative} {x : ComplexSpace (n + k)}
    (hx : x ∈ g.domain r) : Nonempty (LocalWindow f r x) := by
  obtain ⟨W, v, hW, hxW, hsub, hat, hreg, heq⟩ := hf.local_formula r x hx
  exact ⟨⟨W, v, hW, hxW, hsub, hat, hreg, heq⟩⟩

/-- Atom values coming from one tag agree on the overlap of their windows. -/
private lemma atom_value_eq_of_windows {a : PacketAtom C} {r₁ r₂ : a.function.Representative}
    {v₁ v₂ : ComplexSpace (n + k) → ℂ} {W₁ W₂ : Set (ComplexSpace (n + k))}
    (htag : a.function.tag r₁ = a.function.tag r₂)
    (hsub₁ : W₁ ⊆ a.function.domain r₁) (hsub₂ : W₂ ⊆ a.function.domain r₂)
    (heq₁ : EqOn v₁ (a.function.value r₁) W₁) (heq₂ : EqOn v₂ (a.function.value r₂) W₂)
    {y : ComplexSpace (n + k)} (hy₁ : y ∈ W₁) (hy₂ : y ∈ W₂) : v₁ y = v₂ y := by
  rw [heq₁ hy₁, heq₂ hy₂]
  exact a.function.overlap r₁ r₂ htag ⟨hsub₁ hy₁, hsub₂ hy₂⟩

/-- A common window for two formulas at one common lift. -/
private lemma binary_window {F G : LiftedFunction Tag (n + k)} {f g : PacketFormula C}
    (hf : LocalPacketFormula C F f) (hg : LocalPacketFormula C G g) (R : AddRep F G)
    {x : ComplexSpace (n + k)} (hx : x ∈ F.domain R.repF ∩ G.domain R.repG) :
    ∃ (W : Set (ComplexSpace (n + k))) (v : PacketAtom C → ComplexSpace (n + k) → ℂ),
      IsOpen W ∧ x ∈ W ∧ W ⊆ F.domain R.repF ∩ G.domain R.repG ∧
      (∀ a ∈ f.atoms ++ g.atoms, ∃ r' : a.function.Representative,
        a.function.tag r' = R.lift ∧ W ⊆ a.function.domain r' ∧
          EqOn (v a) (a.function.value r') W) ∧
      (∀ y ∈ W, f.RegularAt v y ∧ g.RegularAt v y) ∧
      EqOn (fun y => F.value R.repF y) (f.eval v) W ∧
      EqOn (fun y => G.value R.repG y) (g.eval v) W := by
  classical
  let wF := Classical.choice (localWindow_of hf hx.1)
  let wG := Classical.choice (localWindow_of hg hx.2)
  let W := wF.W ∩ wG.W
  let v : PacketAtom C → ComplexSpace (n + k) → ℂ :=
    fun a y => if a ∈ f.atoms then wF.v a y else wG.v a y
  have hW : IsOpen W := wF.open_W.inter wG.open_W
  have hxW : x ∈ W := ⟨wF.mem_x, wG.mem_x⟩
  have hsub : W ⊆ F.domain R.repF ∩ G.domain R.repG :=
    fun y hy => ⟨wF.sub_dom hy.1, wG.sub_dom hy.2⟩
  have hvF : ∀ a ∈ f.atoms, EqOn (v a) (wF.v a) W := by
    intro a ha y hy
    simp only [v, if_pos ha]
  have hvG : ∀ a ∈ g.atoms, EqOn (v a) (wG.v a) W := by
    intro a ha y hy
    by_cases haF : a ∈ f.atoms
    · obtain ⟨rF, htF, hsF, heF⟩ := wF.atom_rep a haF
      obtain ⟨rG, htG, hsG, heG⟩ := wG.atom_rep a ha
      rw [show v a y = wF.v a y from by simp only [v, if_pos haF]]
      exact atom_value_eq_of_windows
        (by rw [htF, htG, R.coherentF, R.coherentG]) hsF hsG heF heG hy.1 hy.2
    · simp only [v, if_neg haF]
  refine ⟨W, v, hW, hxW, hsub, ?_, ?_, ?_, ?_⟩
  · intro a ha
    simp only [List.mem_append] at ha
    rcases ha with ha | ha
    · obtain ⟨r', htag, hdom, heq⟩ := wF.atom_rep a ha
      refine ⟨r', htag.trans R.coherentF, fun y hy => hdom hy.1, ?_⟩
      intro y hy
      rw [hvF a ha hy]
      exact heq hy.1
    · obtain ⟨r', htag, hdom, heq⟩ := wG.atom_rep a ha
      refine ⟨r', htag.trans R.coherentG, fun y hy => hdom hy.2, ?_⟩
      intro y hy
      rw [hvG a ha hy]
      exact heq hy.2
  · intro y hy
    exact ⟨(packetFormula_regular_congr hW hy f hvF).mpr (wF.regular y hy.1),
      (packetFormula_regular_congr hW hy g hvG).mpr (wG.regular y hy.2)⟩
  · intro y hy
    rw [packetFormula_eval_congr hW f hvF hy]
    exact wF.agrees hy.1
  · intro y hy
    rw [packetFormula_eval_congr hW g hvG hy]
    exact wG.agrees hy.2

/-- A sum of lifted functions is the sum of their formulas. -/
private lemma localPacketFormula_add {F G : LiftedFunction Tag (n + k)}
    {f g : PacketFormula C} (hf : LocalPacketFormula C F f) (hg : LocalPacketFormula C G g) :
    LocalPacketFormula C (liftedAdd F G) (.add f g) := by
  refine ⟨fun R x hx => ?_⟩
  obtain ⟨W, v, hW, hxW, hsub, hat, hreg, hFe, hGe⟩ := binary_window hf hg R hx
  refine ⟨W, v, hW, hxW, hsub, ?_, ?_, ?_⟩
  · intro a ha
    exact hat a ha
  · intro y hy
    simpa [PacketFormula.RegularAt] using hreg y hy
  · intro y hy
    have hFeq : F.value R.repF y = f.eval v y := hFe hy
    have hGeq : G.value R.repG y = g.eval v y := hGe hy
    change F.value R.repF y + G.value R.repG y = f.eval v y + g.eval v y
    rw [hFeq, hGeq]

/-- A product of lifted functions is the product of their formulas. -/
private lemma localPacketFormula_mul {F G : LiftedFunction Tag (n + k)}
    {f g : PacketFormula C} (hf : LocalPacketFormula C F f) (hg : LocalPacketFormula C G g) :
    LocalPacketFormula C (liftedMul F G) (.mul f g) := by
  refine ⟨fun R x hx => ?_⟩
  obtain ⟨W, v, hW, hxW, hsub, hat, hreg, hFe, hGe⟩ := binary_window hf hg R hx
  refine ⟨W, v, hW, hxW, hsub, ?_, ?_, ?_⟩
  · intro a ha
    exact hat a ha
  · intro y hy
    simpa [PacketFormula.RegularAt] using hreg y hy
  · intro y hy
    have hFeq : F.value R.repF y = f.eval v y := hFe hy
    have hGeq : G.value R.repG y = g.eval v y := hGe hy
    change F.value R.repF y * G.value R.repG y = f.eval v y * g.eval v y
    rw [hFeq, hGeq]

/-- The slot derivative of a lifted function is the derivative of its formula. -/
private lemma localPacketFormula_differentiate {gf : LiftedFunction Tag (n + k)}
    {f : PacketFormula C} (hf : LocalPacketFormula C gf f)
    (slot : ComplexDerivativeSlot (n + k)) :
    LocalPacketFormula C (liftedIndependentJet gf [slot]) (.differentiate slot f) := by
  refine ⟨fun r x hx => ?_⟩
  obtain ⟨W, v, hW, hxW, hsub, hat, hreg, heq⟩ := hf.local_formula r x hx
  refine ⟨W, v, hW, hxW, hsub, ?_, ?_, ?_⟩
  · intro a ha
    exact hat a ha
  · intro y hy
    simpa [PacketFormula.RegularAt] using hreg y hy
  · intro y hy
    simpa [liftedIndependentJet, PacketFormula.eval] using complexJet_eqOn [slot] hW heq hy

/-- A finite sum of lifted functions is the sum of their formulas. -/
private lemma localPacketFormula_foldr_add :
    (gs : List (LiftedFunction Tag (n + k))) → (fs : List (PacketFormula C)) →
      List.Forall₂ (fun gf f => LocalPacketFormula C gf f) gs fs →
        LocalPacketFormula C
          (gs.foldr liftedAdd (liftedConstant Tag (n + k) 0))
          (PacketFormula.sum fs)
  | [], [], _ => localPacketFormula_const 0
  | gf :: gs, f :: fs, .cons h hf =>
      localPacketFormula_add h (localPacketFormula_foldr_add gs fs hf)
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
termination_by gs => gs

private lemma map_forall₂ {ι : Type} (l : List ι)
    (G : ι → LiftedFunction Tag (n + k)) (P : ι → PacketFormula C)
    (h : ∀ q, q ∈ l → LocalPacketFormula C (G q) (P q)) :
    List.Forall₂ (fun gf f => LocalPacketFormula C gf f) (l.map G) (l.map P) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons q l ih =>
    exact List.Forall₂.cons (h q List.mem_cons_self)
      (ih fun q' hq => h q' (List.mem_cons_of_mem q hq))

/-- A weighted raw is a constant multiple of the tail raw, or zero. -/
private lemma weightFamily_formula (V : PacketAtlas Tag F n b)
    (hV : ∀ sign α, α.1.val ≠ m → ∃ f : PacketFormula C, LocalPacketFormula C (V.raw sign α) f)
    (q : Fin m) :
    ∀ sign α, α.1.val ≠ m → ∃ f : PacketFormula C,
      LocalPacketFormula C ((weightFamily V p π q).raw sign α) f := by
  intro sign α hm
  classical
  by_cases h : q.val < α.1.val ∧ UnderPrefix p π α
  · obtain ⟨f, hf⟩ := hV sign α hm
    refine ⟨.mul (.constant ((α.2 ⟨q.val, h.1⟩ : ℝ) : ℂ)) f, ?_⟩
    apply localPacketFormula_congr _
      (localPacketFormula_mul (localPacketFormula_const _) hf)
    have heq : (weightFamily V p π q).raw sign α =
        (if h : q.val < α.1.val ∧ UnderPrefix p π α then
          liftedMul (liftedConstant Tag (n + k) ((α.2 ⟨q.val, h.1⟩ : ℝ) : ℂ)) (V.raw sign α)
        else liftedConstant Tag (n + k) 0) := rfl
    rw [heq, dif_pos h]
  · refine ⟨.constant 0, ?_⟩
    apply localPacketFormula_congr _ (localPacketFormula_const 0)
    have heq : (weightFamily V p π q).raw sign α =
        (if h : q.val < α.1.val ∧ UnderPrefix p π α then
          liftedMul (liftedConstant Tag (n + k) ((α.2 ⟨q.val, h.1⟩ : ℝ) : ℂ)) (V.raw sign α)
        else liftedConstant Tag (n + k) 0) := rfl
    rw [heq, dif_neg h]

/-- A prefix-restricted raw is the original raw under the prefix, or zero. -/
private lemma prefixFamily_formula (V : PacketAtlas Tag F n b)
    (hV : ∀ sign α, α.1.val ≠ m → ∃ f : PacketFormula C, LocalPacketFormula C (V.raw sign α) f)
    (q : Fin m) :
    ∀ sign α, α.1.val ≠ m → ∃ f : PacketFormula C,
      LocalPacketFormula C ((prefixFamily V q 0).raw sign α) f := by
  intro sign α hm
  classical
  by_cases h : UnderPrefix q 0 α
  · obtain ⟨f, hf⟩ := hV sign α hm
    refine ⟨f, localPacketFormula_congr ?_ hf⟩
    have heq : (prefixFamily V q 0).raw sign α =
        (if UnderPrefix q 0 α then V.raw sign α else liftedConstant Tag (n + k) 0) := rfl
    rw [heq, if_pos h]
  · refine ⟨.constant 0, localPacketFormula_congr ?_ (localPacketFormula_const 0)⟩
    have heq : (prefixFamily V q 0).raw sign α =
        (if UnderPrefix q 0 α then V.raw sign α else liftedConstant Tag (n + k) 0) := rfl
    rw [heq, if_neg h]

/-- Every factor of a raw product has a local formula, so the product does. -/
private lemma localPacketFormula_rawProduct
    {A B : RawCoefficientFamily Tag m n k b} (sign : Bool) (d : Fin (m + 1)) (μ : Space d.val)
    (hA : ∀ ν : Space d.val, ∃ f : PacketFormula C, LocalPacketFormula C (A.raw sign ⟨d, ν⟩) f)
    (hB : ∀ ν : Space d.val, ∃ f : PacketFormula C, LocalPacketFormula C (B.raw sign ⟨d, ν⟩) f) :
    ∃ f : PacketFormula C, LocalPacketFormula C (liftedRawProduct A B sign d μ) f := by
  classical
  let idx := RawProductIndex A B sign d μ
  let fA : idx → PacketFormula C := fun t => (hA t.val.1).choose
  let fB : idx → PacketFormula C := fun t => (hB t.val.2).choose
  let hfA : ∀ t, LocalPacketFormula C (A.raw sign ⟨d, t.val.1⟩) (fA t) :=
    fun t => (hA t.val.1).choose_spec
  let hfB : ∀ t, LocalPacketFormula C (B.raw sign ⟨d, t.val.2⟩) (fB t) :=
    fun t => (hB t.val.2).choose_spec
  let fs : List (PacketFormula C) :=
    (Finset.univ : Finset idx).toList.map fun t => .mul (fA t) (fB t)
  refine ⟨PacketFormula.sum fs, ⟨fun R x hx => ?_⟩⟩
  have hxP : ∀ t : idx,
      x ∈ (A.raw sign ⟨d, t.val.1⟩).domain (R.left t) ∧
        x ∈ (B.raw sign ⟨d, t.val.2⟩).domain (R.right t) :=
    fun t => (R.mem_domain x).mp hx t
  let winA : ∀ t : idx, LocalWindow (fA t) (R.left t) x :=
    fun t => Classical.choice (localWindow_of (hfA t) (hxP t).1)
  let winB : ∀ t : idx, LocalWindow (fB t) (R.right t) x :=
    fun t => Classical.choice (localWindow_of (hfB t) (hxP t).2)
  let W : Set (ComplexSpace (n + k)) := ⋂ t : idx, (winA t).W ∩ (winB t).W
  have memW {y : ComplexSpace (n + k)} (hy : y ∈ W) (t : idx) :
      y ∈ (winA t).W ∧ y ∈ (winB t).W :=
    (mem_iInter.mp hy) t
  have hW : IsOpen W :=
    isOpen_iInter_of_finite fun t => ((winA t).open_W).inter ((winB t).open_W)
  have hxW : x ∈ W := by
    rw [mem_iInter]
    intro t
    exact ⟨(winA t).mem_x, (winB t).mem_x⟩
  have hWsub : W ⊆ (liftedRawProduct A B sign d μ).domain R := by
    intro y hy
    exact (R.mem_domain y).mpr fun t =>
      ⟨(winA t).sub_dom (memW hy t).1, (winB t).sub_dom (memW hy t).2⟩
  let hasA (a : PacketAtom C) : Prop :=
    ∃ t : idx, a ∈ (fA t).atoms ∨ a ∈ (fB t).atoms
  let v : PacketAtom C → ComplexSpace (n + k) → ℂ := fun a y =>
    if h : hasA a then
      if ha : a ∈ (fA (Classical.choose h)).atoms then (winA (Classical.choose h)).v a y
      else (winB (Classical.choose h)).v a y
    else 0
  have v_at (a : PacketAtom C) (h : hasA a) (y : ComplexSpace (n + k)) :
      v a y = (if ha : a ∈ (fA (Classical.choose h)).atoms then
        (winA (Classical.choose h)).v a y else (winB (Classical.choose h)).v a y) := by
    simp only [v, dif_pos h]
  have v_eq_left : ∀ (q : idx) (a : PacketAtom C), a ∈ (fA q).atoms →
      EqOn (v a) ((winA q).v a) W := by
    intro q a ha y hy
    have hex : hasA a := ⟨q, Or.inl ha⟩
    have hspec := Classical.choose_spec hex
    rw [v_at a hex y]
    by_cases hp : a ∈ (fA (Classical.choose hex)).atoms
    · simp only [dif_pos hp]
      obtain ⟨r₁, ht₁, hs₁, he₁⟩ := (winA (Classical.choose hex)).atom_rep a hp
      obtain ⟨r₂, ht₂, hs₂, he₂⟩ := (winA q).atom_rep a ha
      exact atom_value_eq_of_windows
        (by rw [ht₁, ht₂, R.left_lift (Classical.choose hex), R.left_lift q])
        hs₁ hs₂ he₁ he₂ (memW hy _).1 (memW hy q).1
    · simp only [dif_neg hp]
      have hpB : a ∈ (fB (Classical.choose hex)).atoms := by
        rcases hspec with hpA | hpB
        · exact absurd hpA hp
        · exact hpB
      obtain ⟨r₁, ht₁, hs₁, he₁⟩ := (winB (Classical.choose hex)).atom_rep a hpB
      obtain ⟨r₂, ht₂, hs₂, he₂⟩ := (winA q).atom_rep a ha
      exact atom_value_eq_of_windows
        (by rw [ht₁, ht₂, R.right_lift (Classical.choose hex), R.left_lift q])
        hs₁ hs₂ he₁ he₂ (memW hy _).2 (memW hy q).1
  have v_eq_right : ∀ (q : idx) (a : PacketAtom C), a ∈ (fB q).atoms →
      EqOn (v a) ((winB q).v a) W := by
    intro q a ha y hy
    have hex : hasA a := ⟨q, Or.inr ha⟩
    have hspec := Classical.choose_spec hex
    rw [v_at a hex y]
    by_cases hp : a ∈ (fA (Classical.choose hex)).atoms
    · simp only [dif_pos hp]
      obtain ⟨r₁, ht₁, hs₁, he₁⟩ := (winA (Classical.choose hex)).atom_rep a hp
      obtain ⟨r₂, ht₂, hs₂, he₂⟩ := (winB q).atom_rep a ha
      exact atom_value_eq_of_windows
        (by rw [ht₁, ht₂, R.left_lift (Classical.choose hex), R.right_lift q])
        hs₁ hs₂ he₁ he₂ (memW hy _).1 (memW hy q).2
    · simp only [dif_neg hp]
      have hpB : a ∈ (fB (Classical.choose hex)).atoms := by
        rcases hspec with hpA | hpB
        · exact absurd hpA hp
        · exact hpB
      obtain ⟨r₁, ht₁, hs₁, he₁⟩ := (winB (Classical.choose hex)).atom_rep a hpB
      obtain ⟨r₂, ht₂, hs₂, he₂⟩ := (winB q).atom_rep a ha
      exact atom_value_eq_of_windows
        (by rw [ht₁, ht₂, R.right_lift (Classical.choose hex), R.right_lift q])
        hs₁ hs₂ he₁ he₂ (memW hy _).2 (memW hy q).2
  refine ⟨W, v, hW, hxW, hWsub, ?_, ?_, ?_⟩
  · intro a ha
    rw [mem_atoms_sum] at ha
    obtain ⟨fm, hfm, ha⟩ := ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hfm
    simp only [PacketFormula.atoms, List.mem_append] at ha
    rcases ha with ha | ha
    · obtain ⟨r', htag, hdom, heq⟩ := (winA t).atom_rep a ha
      refine ⟨r', htag.trans (R.left_lift t), fun y hy => hdom (memW hy t).1, ?_⟩
      intro y hy
      rw [v_eq_left t a ha hy]
      exact heq (memW hy t).1
    · obtain ⟨r', htag, hdom, heq⟩ := (winB t).atom_rep a ha
      refine ⟨r', htag.trans (R.right_lift t), fun y hy => hdom (memW hy t).2, ?_⟩
      intro y hy
      rw [v_eq_right t a ha hy]
      exact heq (memW hy t).2
  · intro y hy
    refine packetFormula_sum_regular fs v ?_
    intro fm hfm
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hfm
    simp only [PacketFormula.RegularAt]
    exact ⟨(packetFormula_regular_congr hW hy (fA t) (v_eq_left t)).mpr
        ((winA t).regular y (memW hy t).1),
      (packetFormula_regular_congr hW hy (fB t) (v_eq_right t)).mpr
        ((winB t).regular y (memW hy t).2)⟩
  · intro y hy
    have hterm : ∀ t, (PacketFormula.mul (fA t) (fB t)).eval v y =
        (A.raw sign ⟨d, t.val.1⟩).value (R.left t) y *
          (B.raw sign ⟨d, t.val.2⟩).value (R.right t) y := by
      intro t
      have hAe : (fA t).eval v y = (A.raw sign ⟨d, t.val.1⟩).value (R.left t) y := by
        rw [packetFormula_eval_congr hW (fA t) (v_eq_left t) hy]
        exact ((winA t).agrees (memW hy t).1).symm
      have hBe : (fB t).eval v y = (B.raw sign ⟨d, t.val.2⟩).value (R.right t) y := by
        rw [packetFormula_eval_congr hW (fB t) (v_eq_right t) hy]
        exact ((winB t).agrees (memW hy t).2).symm
      simp only [PacketFormula.eval, hAe, hBe]
    calc (liftedRawProduct A B sign d μ).value R y
        = ∑ t : idx, (A.raw sign ⟨d, t.val.1⟩).value (R.left t) y *
            (B.raw sign ⟨d, t.val.2⟩).value (R.right t) y := rfl
      _ = ((Finset.univ : Finset idx).toList.map (fun t =>
            (A.raw sign ⟨d, t.val.1⟩).value (R.left t) y *
              (B.raw sign ⟨d, t.val.2⟩).value (R.right t) y)).sum :=
          (univ_list_sum _).symm
      _ = ((Finset.univ : Finset idx).toList.map (fun t =>
            (PacketFormula.mul (fA t) (fB t)).eval v y)).sum := by
          apply congrArg List.sum
          apply List.map_congr_left
          intro t _ht
          exact (hterm t).symm
      _ = (fs.map (fun f => f.eval v y)).sum := by
          simp only [fs, List.map_map]
          rfl
      _ = (PacketFormula.sum fs).eval v y := (packetFormula_sum_eval fs v y).symm

/-- Non-terminal raws of a symbol atlas from band `p` on are local formulas. -/
private lemma symRaw_formula (q : Fin m) (hq : p ≤ q) :
    ∀ sign α, α.1.val ≠ m → ∃ f : PacketFormula C,
      LocalPacketFormula C ((symAtlas T.atlas σ q).raw sign α) f := by
  intro sign α hm
  obtain ⟨f, hf⟩ := (σ q hq).formula sign α hm
  refine ⟨f, localPacketFormula_congr ?_ hf⟩
  have hat : symAtlas T.atlas σ q = (σ q hq).atlas := by simp only [symAtlas, dif_pos hq]
  exact congrArg (fun A : PacketAtlas Tag F n b => A.raw sign α) hat

/-- The mixed part of a derivative raw is a finite sum of raw-product formulas. -/
private lemma mixedRaw_formula (sign : Bool) (α : PacketLabel m) (hm : α.1.val ≠ m) :
    ∃ f : PacketFormula C,
      LocalPacketFormula C (mixedRaw T.atlas (symAtlas T.atlas σ) p π sign α) f := by
  classical
  let l : List (Fin m) := (bandsFrom p).toList.filter fun q => q.val < α.1.val
  let rp (q : Fin m) : LiftedFunction Tag (n + k) :=
    liftedRawProduct (weightFamily T.atlas p π q)
      (prefixFamily (symAtlas T.atlas σ q) q 0) sign α.1 α.2
  have hprod : ∀ q, q ∈ l → ∃ f : PacketFormula C, LocalPacketFormula C (rp q) f := by
    intro q hq
    have hqf := List.mem_filter.mp hq
    have hqle : p ≤ q := mem_bandsFrom (Finset.mem_toList.mp hqf.1)
    exact localPacketFormula_rawProduct sign α.1 α.2
      (fun ν => weightFamily_formula T.atlas T.formula q sign ⟨α.1, ν⟩ hm)
      (fun ν => prefixFamily_formula (symAtlas T.atlas σ q) (symRaw_formula T slot σ q hqle) q
        sign ⟨α.1, ν⟩ hm)
  let P : Fin m → PacketFormula C := fun q =>
    if hq : q ∈ l then (hprod q hq).choose else .constant 0
  have hforall : List.Forall₂ (fun gf f => LocalPacketFormula C gf f) (l.map rp) (l.map P) := by
    refine map_forall₂ l rp P ?_
    intro q hq
    have hP : P q = (hprod q hq).choose := by simp only [P, dif_pos hq]
    simpa [hP] using (hprod q hq).choose_spec
  refine ⟨PacketFormula.sum (l.map P), ?_⟩
  apply localPacketFormula_congr _ (localPacketFormula_foldr_add (l.map rp) (l.map P) hforall)
  simpa [l, rp, mixedRaw] using
    (List.foldr_map (f := rp) (g := liftedAdd) (l := l)
      (init := liftedConstant Tag (n + k) 0)).symm

/- Proof sketch. By `derivAtlas_spec` a raw is `derivRaw`: the slot derivative of a tail raw,
plus (beyond band `p`) a finite `liftedAdd` of raw products of weighted tail raws with symbol
raws (or zero raws). Formulas: `PacketFormula.differentiate slot f` for the slot derivative of
a tail formula `f` (`T.formula`; the formula's value is differentiated on the same open window,
`RegularAt` holds on the window, which is open); sums and products of the tail formulas, the
constant weights and the symbol formulas (`(σ q h).formula`) for the mixed part; `constant 0`
for zero raws. Windows intersect at a common tag (compare `productAtlas_formula`). -/
/-- Every non-terminal raw of the derivative atlas is a local packet formula.
Source: 04-calculus.tex:93–109,356–402. -/
theorem derivAtlas_formula :
    ∀ sign α, α.1.val ≠ m → ∃ f : PacketFormula C, LocalPacketFormula C ((derivAtlas T slot σ).raw sign α) f := by
  intro sign α hm
  suffices ∃ f : PacketFormula C,
      LocalPacketFormula C (derivRaw T.atlas (symAtlas T.atlas σ) p π slot sign α) f by
    obtain ⟨f, hf⟩ := this
    exact ⟨f, localPacketFormula_congr ((derivAtlas_spec T slot σ).2.2.2 sign α) hf⟩
  by_cases hr : reachableRawPrefix T.atlas.tree sign (Nat.lt_succ_iff.mp α.1.isLt) α.2
  · have hterm : derivSlotTerm T.atlas slot sign α =
        liftedIndependentJet (T.atlas.raw sign α) [slot] := by
      rw [derivSlotTerm, if_pos hr]
    obtain ⟨f, hf⟩ := T.formula sign α hm
    by_cases hle : α.1.val ≤ p.val
    · refine ⟨.differentiate slot f, ?_⟩
      have heq : derivRaw T.atlas (symAtlas T.atlas σ) p π slot sign α =
          derivSlotTerm T.atlas slot sign α := by
        rw [derivRaw, if_pos hle]
      exact localPacketFormula_congr (heq.trans hterm) (localPacketFormula_differentiate hf slot)
    · obtain ⟨fm, hfm⟩ := mixedRaw_formula T slot σ sign α hm
      refine ⟨.add (.differentiate slot f) fm, ?_⟩
      have heq : derivRaw T.atlas (symAtlas T.atlas σ) p π slot sign α =
          liftedAdd (derivSlotTerm T.atlas slot sign α)
            (mixedRaw T.atlas (symAtlas T.atlas σ) p π sign α) := by
        rw [derivRaw, if_neg hle]
      rw [heq, hterm]
      exact localPacketFormula_add (localPacketFormula_differentiate hf slot) hfm
  · have hterm : derivSlotTerm T.atlas slot sign α = liftedConstant Tag (n + k) 0 := by
      rw [derivSlotTerm, if_neg hr]
    by_cases hle : α.1.val ≤ p.val
    · refine ⟨.constant 0, ?_⟩
      have heq : derivRaw T.atlas (symAtlas T.atlas σ) p π slot sign α =
          liftedConstant Tag (n + k) 0 := by
        rw [derivRaw, if_pos hle, hterm]
      exact localPacketFormula_congr heq (localPacketFormula_const 0)
    · obtain ⟨fm, hfm⟩ := mixedRaw_formula T slot σ sign α hm
      refine ⟨.add (.constant 0) fm, ?_⟩
      have heq : derivRaw T.atlas (symAtlas T.atlas σ) p π slot sign α =
          liftedAdd (liftedConstant Tag (n + k) 0)
            (mixedRaw T.atlas (symAtlas T.atlas σ) p π sign α) := by
        rw [derivRaw, if_neg hle, hterm]
      rw [heq]
      exact localPacketFormula_add (localPacketFormula_const 0) hfm

end

end Hilbert16.OwningSymbols
