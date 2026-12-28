import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.AtlasChildSeries
import Hilbert16.ExponentialMonomial.Pending.PointTaylorRoom
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Background transition jets in actual adjacent rooms -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open Set Filter
open scoped Topology

/-- Independent jets depend only on values on an open neighborhood. -/
private theorem complexIndependentJet_eqOn {n : ℕ} {f g : ComplexSpace n → ℂ}
    {O : Set (ComplexSpace n)} (hO : IsOpen O) (hfg : EqOn f g O) :
    ∀ word : List (ComplexDerivativeSlot n),
      EqOn (complexIndependentJet word f) (complexIndependentJet word g) O
  | [] => hfg
  | (_j, _b) :: rest => fun z hz => by
    have hev : complexIndependentJet rest f =ᶠ[𝓝 z] complexIndependentJet rest g := by
      filter_upwards [hO.mem_nhds hz] with w hw
      exact complexIndependentJet_eqOn hO hfg rest hw
    show fderiv ℝ (complexIndependentJet rest f) z _ =
      fderiv ℝ (complexIndependentJet rest g) z _
    rw [hev.fderiv_eq]

private theorem packetSum_eval {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (fs : List (PacketFormula C))
    (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).eval v x = (fs.map fun t => t.eval v x).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change f.eval v x + (PacketFormula.sum fs).eval v x = f.eval v x + _
    rw [ih]
    rfl

private theorem packetSum_mem_atoms {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (atom : PacketAtom C)
    (fs : List (PacketFormula C)) {f : PacketFormula C}
    (hf : f ∈ fs) (ha : atom ∈ f.atoms) :
    atom ∈ (PacketFormula.sum fs).atoms := by
  induction fs with
  | nil => cases hf
  | cons g gs ih =>
    rw [List.mem_cons] at hf
    rw [PacketFormula.sum, List.foldr_cons, PacketFormula.atoms, List.mem_append]
    rcases hf with rfl | hf
    · exact Or.inl ha
    · exact Or.inr (ih hf)

private theorem childLabel_eq {m : ℕ} (j : Fin m) (α : Space j.val) (a : ℝ)
    (h : j.val + 1 < m) :
    PacketLabel.child j α a =
      (⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, Fin.snoc α a⟩ : PacketLabel m) := by
  apply Sigma.ext
  · apply Fin.ext
    simp [PacketLabel.child, Fin.castSucc]
  · simp [PacketLabel.child, Fin.val_mk]

private theorem lifted_value_cast {Tag : Type} {m n : ℕ} {p q : PacketLabel m}
    (g : PacketLabel m → LiftedFunction Tag n) (h : p = q)
    (r : (g p).Representative) (x : ComplexSpace n) :
    (g p).value r x = (g q).value (h ▸ r) x := by
  subst h
  rfl

private theorem lifted_tag_cast {Tag : Type} {m n : ℕ} {p q : PacketLabel m}
    (g : PacketLabel m → LiftedFunction Tag n) (h : p = q)
    (r : (g p).Representative) :
    (g p).tag r = (g q).tag (h ▸ r) := by
  subst h
  rfl

private theorem lifted_mem_cast {Tag : Type} {m n : ℕ} {p q : PacketLabel m}
    (g : PacketLabel m → LiftedFunction Tag n) (h : p = q)
    (r : (g p).Representative) (x : ComplexSpace n) :
    x ∈ (g p).domain r ↔ x ∈ (g q).domain (h ▸ r) := by
  subst h
  rfl

private theorem factor_term_value {m d : ℕ} (v : TermValuation m d) (l : Fin m)
    (β : Space d) :
    (TaylorTerm.factor l β).value v = v.factor (l, β) := by
  unfold TaylorTerm.value TaylorTerm.factor
  simp only [List.map_singleton, List.prod_singleton, Pi.zero_apply, Nat.cast_zero,
    Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, neg_zero, Complex.exp_zero,
    one_mul, mul_one]

private theorem valuation_factor_eq {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {sign : Bool} {band : Fin m}
    {terms : List (TaylorTerm m band.val)} (R : TaylorRoom C sign band terms)
    (x : ComplexSpace (n + k)) {f : Fin m × Space band.val}
    (hf : f ∈ termFactors terms) :
    (R.valuation x).factor f = R.factorValue x ⟨f, hf⟩ := by
  simp only [TaylorRoom.valuation]
  exact dite_eq_left hf

private theorem atlasChild_factor_mem {m d : ℕ} (l : Fin m) (α : Space d)
    (children : Finset ℝ) {a : ℝ} (ha : a ∈ children.toList) :
    (l, Fin.snoc α a) ∈ termFactors (atlasChildTerms l α children) := by
  refine mem_termFactors (τ := TaylorTerm.factor l (Fin.snoc α a)) ?_ ?_
  · rw [atlasChildTerms]
    refine List.mem_map.2 ⟨(a, TaylorTerm.factor l (Fin.snoc α a)), ?_, rfl⟩
    rw [atlasChildSeries]
    exact List.mem_map.2 ⟨a, ha, rfl⟩
  · simp only [TaylorTerm.factor]
    exact List.mem_cons_self

private theorem backgroundLabel_of_sum_atom {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ)
    {atom : PacketAtom C}
    (h : atom ∈ (PacketFormula.sum (terms.map fun a : ℝ =>
      PacketFormula.mul
        (PacketFormula.exp (PacketFormula.mul (PacketFormula.constant (-(a : ℂ)))
          (PacketFormula.exp (PacketFormula.atom (.logarithm sign j j)))))
        (PacketFormula.atom (.backgroundRaw l sign (PacketLabel.child j α a))))).atoms) :
    atom ∈ (PacketFormula.backgroundLabelTransition l sign j α terms).atoms := by
  unfold PacketFormula.backgroundLabelTransition PacketFormula.sub PacketFormula.neg
  simp only [PacketFormula.atoms, List.nil_append, List.mem_append, List.mem_singleton]
  exact Or.inr h

private theorem backgroundLabel_parent_mem {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ) :
    PacketAtom.backgroundRaw (C := C) l sign ⟨j.castSucc, α⟩ ∈
      (PacketFormula.backgroundLabelTransition (C := C) l sign j α terms).atoms := by
  unfold PacketFormula.backgroundLabelTransition PacketFormula.sub PacketFormula.neg
  simp only [PacketFormula.atoms, List.nil_append]
  exact List.mem_append.2 (Or.inl List.mem_cons_self)

private theorem backgroundLabel_log_child_mem {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ)
    {a : ℝ} (ha : a ∈ terms) :
    PacketAtom.logarithm (C := C) sign j j ∈
      (PacketFormula.backgroundLabelTransition (C := C) l sign j α terms).atoms ∧
    PacketAtom.backgroundRaw (C := C) l sign (PacketLabel.child j α a) ∈
      (PacketFormula.backgroundLabelTransition (C := C) l sign j α terms).atoms := by
  let term : PacketFormula C :=
    PacketFormula.mul
      (PacketFormula.exp (PacketFormula.mul (PacketFormula.constant (-(a : ℂ)))
        (PacketFormula.exp (PacketFormula.atom (.logarithm sign j j)))))
      (PacketFormula.atom (.backgroundRaw l sign (PacketLabel.child j α a)))
  have hats : term.atoms =
      [PacketAtom.logarithm (C := C) sign j j] ++
        [PacketAtom.backgroundRaw (C := C) l sign (PacketLabel.child j α a)] := by
    unfold term
    simp only [PacketFormula.atoms, List.nil_append]
  have hlog : PacketAtom.logarithm (C := C) sign j j ∈ term.atoms := by
    rw [hats]
    exact List.mem_append.2 (Or.inl List.mem_cons_self)
  have hchild : PacketAtom.backgroundRaw (C := C) l sign (PacketLabel.child j α a) ∈ term.atoms := by
    rw [hats]
    exact List.mem_append.2 (Or.inr List.mem_cons_self)
  have hterm : term ∈ terms.map (fun b : ℝ =>
      PacketFormula.mul (C := C)
        (PacketFormula.exp (PacketFormula.mul (PacketFormula.constant (-(b : ℂ)))
          (PacketFormula.exp (PacketFormula.atom (PacketAtom.logarithm sign j j)))))
        (PacketFormula.atom (PacketAtom.backgroundRaw l sign (PacketLabel.child j α b)))) :=
    List.mem_map.2 ⟨a, ha, rfl⟩
  exact ⟨backgroundLabel_of_sum_atom (C := C) l sign j α terms
      (packetSum_mem_atoms _ _ hterm hlog),
    backgroundLabel_of_sum_atom (C := C) l sign j α terms
      (packetSum_mem_atoms _ _ hterm hchild)⟩

/-- The actual finite transition formula has the same independent jets in
any matching current room and common next-band child room. Use V.local_formula
at z; intersect its open neighborhood with the supplied representative domains.
LiftedFunction.overlap identifies every atom there. Each coefficient is the
single TaylorTerm.factor in atlasChildSeries, with membership in the complete
atlasChildTerms list, so its valuation is never an off-list zero. Apply local
jet congruence on that intersection for every word simultaneously.
Source: 04-calculus.tex:101–109,141–158,291–308,315–346. -/
theorem backgroundLabelTransition_jet_eq_rooms {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {Q : PacketRequest m n k b} {T : PacketTest F n b Q}
    (E : PacketEvaluation C T) (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val)
    (children : Finset ℝ) {D : Set ℂ}
    (V : FormulaEvaluation E
      (PacketFormula.backgroundLabelTransition l sign j α children.toList) D)
    (hnext : j.val + 1 < m) {z : ℂ} (hz : z ∈ D)
    (s : CurrentRoom C sign j)
    (hs : s.lift = E.lift sign j) (hxs : T.input z ∈ s.domain)
    (r : ((C.backgroundAtlas l).raw sign ⟨j.castSucc, α⟩).Representative)
    (hr : ((C.backgroundAtlas l).raw sign ⟨j.castSucc, α⟩).tag r = E.lift sign j)
    (hxr : T.input z ∈ ((C.backgroundAtlas l).raw sign ⟨j.castSucc, α⟩).domain r)
    (S : TaylorRoom C sign ⟨j.val + 1, hnext⟩
      (atlasChildTerms l α children))
    (hS : S.room.lift = E.lift sign ⟨j.val + 1, hnext⟩)
    (hxS : T.input z ∈ S.domain) :
    ∀ word : List (ComplexDerivativeSlot (n + k)),
      V.jet word z = complexIndependentJet word
        (fun x => ((C.backgroundAtlas l).raw sign ⟨j.castSucc, α⟩).value r x -
          TaylorSeries.value (S.valuation x) (s.scaleValue j x)
            (atlasChildSeries l α children)) (T.input z) := by
  intro word
  obtain ⟨W, v, hW, hzW, hatoms, -, hjet⟩ := V.local_formula z hz
  let parentRaw := (C.backgroundAtlas l).raw sign ⟨j.castSucc, α⟩
  let O : Set (ComplexSpace (n + k)) :=
    W ∩ parentRaw.domain r ∩ s.domain ∩ S.domain
  have hO : IsOpen O :=
    ((hW.inter (parentRaw.domain_open r)).inter s.domain_open).inter S.domain_open
  have hzO : T.input z ∈ O := ⟨⟨⟨hzW, hxr⟩, hxs⟩, hxS⟩
  let childTerm : ℝ → PacketFormula C := fun c =>
    PacketFormula.mul
      (PacketFormula.exp (PacketFormula.mul (PacketFormula.constant (-(c : ℂ)))
        (PacketFormula.exp (PacketFormula.atom (.logarithm sign j j)))))
      (PacketFormula.atom (.backgroundRaw l sign (PacketLabel.child j α c)))
  let target : ComplexSpace (n + k) → ℂ := fun x =>
    parentRaw.value r x - TaylorSeries.value (S.valuation x) (s.scaleValue j x)
      (atlasChildSeries l α children)
  have hEq : EqOn
      ((PacketFormula.backgroundLabelTransition l sign j α children.toList).eval v)
      target O := by
    intro x hx
    rcases hx with ⟨⟨⟨hxW, hxp⟩, hxsx⟩, hxSx⟩
    have hparent : v (.backgroundRaw l sign ⟨j.castSucc, α⟩) x = parentRaw.value r x := by
      obtain ⟨rP, htagP, hdomP, heqP⟩ :=
        hatoms _ (backgroundLabel_parent_mem (C := C) l sign j α children.toList)
      have htag : parentRaw.tag rP = parentRaw.tag r :=
        htagP.trans ((E.backgroundRaw_lift l sign j α).trans hr.symm)
      exact (heqP hxW).trans (parentRaw.overlap rP r htag ⟨hdomP hxW, hxp⟩)
    have hterm : ∀ c ∈ children.toList, (childTerm c).eval v x =
        TaylorSeries.weight (s.scaleValue j x) c *
          (TaylorTerm.factor l (Fin.snoc α c)).value (S.valuation x) := by
      intro c hc
      have hmem :=
        backgroundLabel_log_child_mem (C := C) l sign j α children.toList hc
      obtain ⟨rL, htagL, hdomL, heqL⟩ := hatoms _ hmem.1
      have hscale : Complex.exp (v (.logarithm sign j j) x) = s.scaleValue j x := by
        have htag : (C.logarithm sign j j).tag rL =
            (C.logarithm sign j j).tag (s.logarithm j) :=
          htagL.trans ((E.logarithm_lift sign j j).trans
            (hs.symm.trans (s.logarithm_lift j).symm))
        have hover := (C.logarithm sign j j).overlap rL (s.logarithm j) htag
          ⟨hdomL hxW, ((s.mem_domain x).mp hxsx).1 j⟩
        unfold CurrentRoom.scaleValue
        exact congrArg Complex.exp ((heqL hxW).trans hover)
      obtain ⟨rC, htagC, hdomC, heqC⟩ := hatoms _ hmem.2
      have hf := atlasChild_factor_mem l α children hc
      let g : PacketLabel m → LiftedFunction Tag (n + k) :=
        fun label => (C.backgroundAtlas l).raw sign label
      let nextLabel : PacketLabel m :=
        ⟨(⟨j.val + 1, hnext⟩ : Fin m).castSucc, Fin.snoc α c⟩
      have hlabel : PacketLabel.child j α c = nextLabel := childLabel_eq j α c hnext
      have hchildRaw : v (.backgroundRaw l sign (PacketLabel.child j α c)) x =
          (g nextLabel).value (S.factor ⟨(l, Fin.snoc α c), hf⟩) x := by
        have htag : (g nextLabel).tag (hlabel ▸ rC) =
            (g nextLabel).tag (S.factor ⟨(l, Fin.snoc α c), hf⟩) := by
          have hcast : (g (PacketLabel.child j α c)).tag rC =
              (PacketAtom.evaluation E
                (PacketAtom.backgroundRaw l sign (PacketLabel.child j α c))).lift :=
            htagC
          rw [← lifted_tag_cast g hlabel rC, hcast, hlabel]
          exact (E.backgroundRaw_lift l sign ⟨j.val + 1, hnext⟩ (Fin.snoc α c)).trans
            (hS.symm.trans (S.factor_lift ⟨(l, Fin.snoc α c), hf⟩).symm)
        have hxC : x ∈ (g nextLabel).domain (hlabel ▸ rC) :=
          (lifted_mem_cast g hlabel rC x).mp (hdomC hxW)
        have hxF : x ∈ (g nextLabel).domain (S.factor ⟨(l, Fin.snoc α c), hf⟩) :=
          ((S.mem_domain x).mp hxSx).2 ⟨(l, Fin.snoc α c), hf⟩
        exact (heqC hxW).trans <|
          (lifted_value_cast g hlabel rC x).trans <|
            (g nextLabel).overlap (hlabel ▸ rC) (S.factor ⟨(l, Fin.snoc α c), hf⟩)
              htag ⟨hxC, hxF⟩
      have hfactor : v (.backgroundRaw l sign (PacketLabel.child j α c)) x =
          (TaylorTerm.factor l (Fin.snoc α c)).value (S.valuation x) := by
        rw [hchildRaw]
        change S.factorValue x ⟨(l, Fin.snoc α c), hf⟩ = _
        rw [← valuation_factor_eq S x hf, ← factor_term_value]
      simp only [childTerm, PacketFormula.eval, hscale, TaylorSeries.weight, hfactor]
    have hLHS :
        (PacketFormula.backgroundLabelTransition l sign j α children.toList).eval v x =
          v (.backgroundRaw l sign ⟨j.castSucc, α⟩) x -
            (children.toList.map fun c => (childTerm c).eval v x).sum := by
      simp only [PacketFormula.backgroundLabelTransition, PacketFormula.sub,
        PacketFormula.neg, PacketFormula.eval]
      rw [packetSum_eval, neg_one_mul, ← sub_eq_add_neg, List.map_map]
      refine congrArg (fun t =>
        v (.backgroundRaw l sign ⟨j.castSucc, α⟩) x - t) (congrArg List.sum ?_)
      refine List.map_congr_left ?_
      intro c _
      simp only [Function.comp_def, childTerm]
    have hseries :
        TaylorSeries.value (S.valuation x) (s.scaleValue j x)
          (atlasChildSeries l α children) =
          (children.toList.map fun c =>
            TaylorSeries.weight (s.scaleValue j x) c *
              (TaylorTerm.factor l (Fin.snoc α c)).value (S.valuation x)).sum := by
      simp only [TaylorSeries.value, atlasChildSeries, List.map_map, Function.comp_def]
    unfold target
    rw [hLHS, hparent, hseries]
    exact congrArg (fun t => parentRaw.value r x - t)
      (congrArg List.sum (List.map_congr_left fun c hc => hterm c hc))
  exact (hjet word).trans (complexIndependentJet_eqOn hO hEq word hzO)

end Hilbert16.ExponentialMonomial
