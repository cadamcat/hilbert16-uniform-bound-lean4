import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.AtlasChildSeries
import Hilbert16.ExponentialMonomial.Pending.BackgroundRoomRealization
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.ExponentialTranslation
import Hilbert16.PacketCalculus.MonomialFormula
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # The positive part of an actual background transition -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open Classical Set Filter
open scoped Topology

private theorem packetLabel_child_castSucc {m : ℕ} (j : Fin m) (α : Space j.val) (a : ℝ)
    (h : j.val + 1 < m) :
    PacketLabel.child j α a =
      (⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, Fin.snoc α a⟩ : PacketLabel m) := by
  apply Sigma.ext
  · apply Fin.ext
    simp [PacketLabel.child, Fin.castSucc]
  · simp [PacketLabel.child, Fin.val_mk]

private theorem cast_tag {Tag : Type} {d : ℕ} {g g' : LiftedFunction Tag d}
    (h : g = g') (r : g.Representative) :
    g'.tag (cast (congrArg LiftedFunction.Representative h) r) = g.tag r := by
  subst h
  rfl

private theorem cast_value {Tag : Type} {d : ℕ} {g g' : LiftedFunction Tag d}
    (h : g = g') (r : g.Representative) (x : ComplexSpace d) :
    g'.value (cast (congrArg LiftedFunction.Representative h) r) x = g.value r x := by
  subst h
  rfl

private theorem cast_domain {Tag : Type} {d : ℕ} {g g' : LiftedFunction Tag d}
    (h : g = g') (r : g.Representative) :
    g'.domain (cast (congrArg LiftedFunction.Representative h) r) = g.domain r := by
  subst h
  rfl

private theorem factorTerm_value {m d : ℕ} (v : TermValuation m d) (l : Fin m) (α : Space d) :
    (TaylorTerm.factor l α).value v = v.factor (l, α) := by
  simp only [TaylorTerm.value, TaylorTerm.factor, Pi.zero_apply]
  simp only [Nat.cast_zero, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero,
    Complex.exp_zero, neg_zero, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, one_mul]

private theorem atlasChild_factor_mem {m d : ℕ} (l : Fin m) (α : Space d)
    {children : Finset ℝ} {a : ℝ} (ha : a ∈ children.toList) :
    (l, Fin.snoc α a) ∈ termFactors (atlasChildTerms l α children) := by
  exact mem_termFactors (τ := TaylorTerm.factor l (Fin.snoc α a))
    (by
      unfold atlasChildTerms atlasChildSeries
      rw [List.map_map]
      exact List.mem_map.mpr ⟨a, ha, rfl⟩)
    (by simp [TaylorTerm.factor])

private theorem atlasChildSeries_value_eq {m d : ℕ} (v : TermValuation m (d + 1)) (Z : ℂ)
    (l : Fin m) (α : Space d) (children : Finset ℝ) :
    TaylorSeries.value v Z (atlasChildSeries l α children) =
      (children.toList.map fun a =>
        TaylorSeries.weight Z a * v.factor (l, Fin.snoc α a)).sum := by
  unfold TaylorSeries.value atlasChildSeries
  simp only [List.map_map, Function.comp_def]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro a _
  rw [factorTerm_value]

private theorem backgroundTransition_eval_eq {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (l : Fin m) (sign : Bool) (j : Fin m) (terms : List ℝ)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (PacketFormula.backgroundTransition l sign j terms).eval v x =
      v (PacketAtom.background sign j l) x +
        (-1 : ℂ) * (terms.map fun a : ℝ =>
          Complex.exp ((-(a : ℂ)) * Complex.exp (v (PacketAtom.logarithm sign j j) x)) *
            v (PacketAtom.backgroundRaw l sign (PacketLabel.child j (0 : Space j.val) a)) x).sum := by
  unfold PacketFormula.backgroundTransition PacketFormula.sub PacketFormula.neg
  simp only [PacketFormula.eval]
  refine congrArg (fun t => v (PacketAtom.background sign j l) x + (-1 : ℂ) * t) ?_
  rw [formula_sum_eval]
  simp only [List.map_map, Function.comp_def]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro a _
  simp [PacketFormula.eval]

private theorem backgroundTransition_term_atoms {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (l : Fin m) (sign : Bool) (j : Fin m) (a : ℝ) (c : PacketAtom C) :
    c ∈ (PacketFormula.mul
        (PacketFormula.exp (PacketFormula.mul (PacketFormula.constant (-(a : ℂ)))
          (PacketFormula.exp (PacketFormula.atom (PacketAtom.logarithm sign j j)))))
        (PacketFormula.atom
          (PacketAtom.backgroundRaw l sign (PacketLabel.child j (0 : Space j.val) a)))).atoms ↔
      c = PacketAtom.logarithm sign j j ∨
        c = PacketAtom.backgroundRaw l sign (PacketLabel.child j (0 : Space j.val) a) := by
  simp [PacketFormula.atoms]

private theorem mem_backgroundTransition_atoms {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (l : Fin m) (sign : Bool) (j : Fin m) (terms : List ℝ) (c : PacketAtom C) :
    c ∈ (PacketFormula.backgroundTransition l sign j terms).atoms ↔
      c = PacketAtom.background sign j l ∨
        ∃ t ∈ terms, c = PacketAtom.logarithm sign j j ∨
          c = PacketAtom.backgroundRaw l sign
            (PacketLabel.child j (0 : Space j.val) t) := by
  unfold PacketFormula.backgroundTransition PacketFormula.sub PacketFormula.neg
  simp only [PacketFormula.atoms, List.mem_append, List.mem_singleton, List.mem_nil_iff,
    false_or, formula_sum_atoms, List.mem_map]
  constructor
  · rintro (hc | ⟨_f, ⟨t, ht, rfl⟩, hcf⟩)
    · exact Or.inl hc
    · exact Or.inr ⟨t, ht, (backgroundTransition_term_atoms l sign j t c).1 hcf⟩
  · rintro (hc | ⟨t, ht, hc⟩)
    · exact Or.inl hc
    · exact Or.inr ⟨_, ⟨t, ht, rfl⟩, (backgroundTransition_term_atoms l sign j t c).2 hc⟩

/-- The actual finite transition formula has the same independent jets in
any matching current room and common next-band child room. Use V.local_formula
at z; intersect its open neighborhood with the supplied representative domains.
LiftedFunction.overlap identifies every atom there. Each coefficient is the
single TaylorTerm.factor in atlasChildSeries, with membership in the complete
atlasChildTerms list, so its valuation is never an off-list zero. Apply local
jet congruence on that intersection for every word simultaneously.
Source: 04-calculus.tex:101–109,141–158,291–308,315–346. -/
private theorem private_backgroundTransition_jet_eq_rooms {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {Q : PacketRequest m n k b} {T : PacketTest F n b Q}
    (E : PacketEvaluation C T) (l : Fin m) (sign : Bool) (j : Fin m)
    (children : Finset ℝ) {D : Set ℂ}
    (V : FormulaEvaluation E
      (PacketFormula.backgroundTransition l sign j children.toList) D)
    (hnext : j.val + 1 < m) {z : ℂ} (hz : z ∈ D)
    (s : CurrentRoom C sign j)
    (hs : s.lift = E.lift sign j) (hxs : T.input z ∈ s.domain)
    (S : TaylorRoom C sign ⟨j.val + 1, hnext⟩
      (atlasChildTerms l (0 : Space j.val) children))
    (hS : S.room.lift = E.lift sign ⟨j.val + 1, hnext⟩)
    (hxS : T.input z ∈ S.domain) :
    ∀ word : List (ComplexDerivativeSlot (n + k)),
      V.jet word z = complexIndependentJet word
        (fun x => (C.background sign j l).value (s.background l) x -
          TaylorSeries.value (S.valuation x) (s.scaleValue j x)
            (atlasChildSeries l (0 : Space j.val) children)) (T.input z) := by
  intro word
  obtain ⟨W, v, hW, hWz, hreps, -, hjet⟩ := V.local_formula z hz
  rw [hjet word]
  let U : Set (ComplexSpace (n + k)) := W ∩ s.domain ∩ S.domain
  have hU : IsOpen U := (hW.inter s.domain_open).inter S.domain_open
  have hxU : T.input z ∈ U := ⟨⟨hWz, hxs⟩, hxS⟩
  have hparent_atom :
      PacketAtom.background sign j l ∈
        (PacketFormula.backgroundTransition l sign j children.toList).atoms :=
    (mem_backgroundTransition_atoms (C := C) l sign j children.toList
      (PacketAtom.background sign j l)).2 (Or.inl rfl)
  have hagree : EqOn
      ((PacketFormula.backgroundTransition l sign j children.toList).eval v)
      (fun x => (C.background sign j l).value (s.background l) x -
        TaylorSeries.value (S.valuation x) (s.scaleValue j x)
          (atlasChildSeries l (0 : Space j.val) children)) U := by
    intro x hx
    have hxW : x ∈ W := hx.1.1
    have hxsx : x ∈ s.domain := hx.1.2
    have hxSx : x ∈ S.domain := hx.2
    have hparent : v (PacketAtom.background sign j l) x =
        (C.background sign j l).value (s.background l) x := by
      obtain ⟨r, htag, hsub, heq⟩ := hreps _ hparent_atom
      have htag1 : (C.background sign j l).tag r = (E.background sign j l).lift := by
        simpa [PacketAtom.function, PacketAtom.evaluation] using htag
      have htags : (C.background sign j l).tag r =
          (C.background sign j l).tag (s.background l) :=
        (htag1.trans (E.background_lift sign j l)).trans
          ((s.background_lift l).trans hs).symm
      exact (heq hxW).trans ((C.background sign j l).overlap r (s.background l) htags
        ⟨hsub hxW, ((s.mem_domain x).mp hxsx).2 l⟩)
    have hchild : ∀ a ∈ children.toList,
        v (PacketAtom.logarithm sign j j) x =
          (C.logarithm sign j j).value (s.logarithm j) x ∧
        v (PacketAtom.backgroundRaw l sign (PacketLabel.child j (0 : Space j.val) a)) x =
          (S.valuation x).factor (l, Fin.snoc (0 : Space j.val) a) := by
      intro a ha
      have hlog_mem :
          PacketAtom.logarithm sign j j ∈
            (PacketFormula.backgroundTransition l sign j children.toList).atoms :=
        (mem_backgroundTransition_atoms (C := C) l sign j children.toList
          (PacketAtom.logarithm sign j j)).2 (Or.inr ⟨a, ha, Or.inl rfl⟩)
      have hraw_mem :
          PacketAtom.backgroundRaw l sign (PacketLabel.child j (0 : Space j.val) a) ∈
            (PacketFormula.backgroundTransition l sign j children.toList).atoms :=
        (mem_backgroundTransition_atoms (C := C) l sign j children.toList
          (PacketAtom.backgroundRaw l sign
            (PacketLabel.child j (0 : Space j.val) a))).2
          (Or.inr ⟨a, ha, Or.inr rfl⟩)
      obtain ⟨rL, htagL, hsubL, heqL⟩ := hreps _ hlog_mem
      have htagL1 : (C.logarithm sign j j).tag rL = (E.logarithm sign j j).lift := by
        simpa [PacketAtom.function, PacketAtom.evaluation] using htagL
      have htagsL : (C.logarithm sign j j).tag rL =
          (C.logarithm sign j j).tag (s.logarithm j) :=
        (htagL1.trans (E.logarithm_lift sign j j)).trans
          ((s.logarithm_lift j).trans hs).symm
      have hlog : v (PacketAtom.logarithm sign j j) x =
          (C.logarithm sign j j).value (s.logarithm j) x :=
        (heqL hxW).trans ((C.logarithm sign j j).overlap rL (s.logarithm j) htagsL
          ⟨hsubL hxW, ((s.mem_domain x).mp hxsx).1 j⟩)
      obtain ⟨r, htag, hsub, heq⟩ := hreps _ hraw_mem
      let β : Space (j.val + 1) := Fin.snoc (0 : Space j.val) a
      let g' := (C.backgroundAtlas l).raw sign
        ⟨(⟨j.val + 1, hnext⟩ : Fin m).castSucc, β⟩
      have hg : (PacketAtom.backgroundRaw (C := C) l sign
          (PacketLabel.child j (0 : Space j.val) a)).function = g' :=
        (by rfl : (PacketAtom.backgroundRaw (C := C) l sign
            (PacketLabel.child j (0 : Space j.val) a)).function =
          (C.backgroundAtlas l).raw sign (PacketLabel.child j (0 : Space j.val) a)).trans
          (congrArg ((C.backgroundAtlas l).raw sign)
            (packetLabel_child_castSucc j (0 : Space j.val) a hnext))
      let r' : g'.Representative :=
        cast (congrArg LiftedFunction.Representative hg) r
      have hliftRaw : (E.backgroundRaw l sign
          (PacketLabel.child j (0 : Space j.val) a)).lift =
          E.lift sign ⟨j.val + 1, hnext⟩ := by
        rw [packetLabel_child_castSucc j (0 : Space j.val) a hnext]
        exact E.backgroundRaw_lift l sign ⟨j.val + 1, hnext⟩ β
      have htag1 : (PacketAtom.backgroundRaw l sign
          (PacketLabel.child j (0 : Space j.val) a)).function.tag r =
          (E.backgroundRaw l sign (PacketLabel.child j (0 : Space j.val) a)).lift := by
        simpa [PacketAtom.evaluation] using htag
      have htag' : g'.tag r' = E.lift sign ⟨j.val + 1, hnext⟩ :=
        (cast_tag hg r).trans (htag1.trans hliftRaw)
      let hmem := atlasChild_factor_mem l (0 : Space j.val) ha
      have htagS : g'.tag (S.factor ⟨(l, β), hmem⟩) =
          E.lift sign ⟨j.val + 1, hnext⟩ :=
        (S.factor_lift ⟨(l, β), hmem⟩).trans hS
      have hx_r : x ∈ g'.domain r' := by
        rw [cast_domain hg r]
        exact hsub hxW
      have hx_f : x ∈ g'.domain (S.factor ⟨(l, β), hmem⟩) :=
        ((S.mem_domain x).mp hxSx).2 ⟨(l, β), hmem⟩
      have hover := g'.overlap r' (S.factor ⟨(l, β), hmem⟩)
        (htag'.trans htagS.symm) ⟨hx_r, hx_f⟩
      have hraw : v (PacketAtom.backgroundRaw l sign
          (PacketLabel.child j (0 : Space j.val) a)) x =
          (S.valuation x).factor (l, β) := by
        calc
          v (PacketAtom.backgroundRaw l sign
              (PacketLabel.child j (0 : Space j.val) a)) x
            = (PacketAtom.backgroundRaw l sign
                (PacketLabel.child j (0 : Space j.val) a)).function.value r x := heq hxW
          _ = g'.value r' x := (cast_value hg r x).symm
          _ = g'.value (S.factor ⟨(l, β), hmem⟩) x := hover
          _ = S.factorValue x ⟨(l, β), hmem⟩ := by
              unfold TaylorRoom.factorValue
              rfl
          _ = (S.valuation x).factor (l, β) := by
              unfold TaylorRoom.valuation
              dsimp
              rw [dite_eq_left hmem]
      exact ⟨hlog, hraw⟩
    rw [backgroundTransition_eval_eq, hparent]
    change _ =
      (C.background sign j l).value (s.background l) x -
        TaylorSeries.value (S.valuation x) (s.scaleValue j x)
          (atlasChildSeries l (0 : Space j.val) children)
    rw [sub_eq_add_neg]
    refine congrArg (fun t => (C.background sign j l).value (s.background l) x + t) ?_
    rw [← neg_one_mul (TaylorSeries.value (S.valuation x) (s.scaleValue j x)
      (atlasChildSeries l (0 : Space j.val) children))]
    refine congrArg (fun t => (-1 : ℂ) * t) ?_
    rw [atlasChildSeries_value_eq (S.valuation x) (s.scaleValue j x)
      l (0 : Space j.val) children]
    refine congrArg List.sum (List.map_congr_left ?_)
    intro a ha
    rcases hchild a ha with ⟨hlog, hraw⟩
    rw [hlog, hraw]
    unfold TaylorSeries.weight CurrentRoom.scaleValue
    rfl
  have hev : ((PacketFormula.backgroundTransition l sign j children.toList).eval v) =ᶠ[nhds (T.input z)]
      (fun x => (C.background sign j l).value (s.background l) x -
        TaylorSeries.value (S.valuation x) (s.scaleValue j x)
          (atlasChildSeries l (0 : Space j.val) children)) := by
    filter_upwards [hU.mem_nhds hxU] with y hy
    exact hagree hy
  exact (complexIndependentJet_eventuallyEq hev word).self_of_nhds


private theorem snoc_zero_zero {d : ℕ} :
    Fin.snoc (0 : Space d) (0 : ℝ) = (0 : Space (d + 1)) := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp [Fin.snoc_last]
  · intro t
    simp [Fin.snoc_castSucc]

private theorem factor_zero_eq_background {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (sign : Bool) (j : Fin m) (hnext : j.val + 1 < m) (l : Fin m)
    (children : Finset ℝ) (hzero : (0 : ℝ) ∈ children)
    (S : TaylorRoom C sign ⟨j.val + 1, hnext⟩
      (atlasChildTerms l (0 : Space j.val) children))
    (x : ComplexSpace (n + k)) (hx : x ∈ S.domain) :
    (S.valuation x).factor (l, (0 : Space (j.val + 1))) =
      (C.background sign ⟨j.val + 1, hnext⟩ l).value (S.room.background l) x := by
  have hmem0 : (0 : ℝ) ∈ children.toList := Finset.mem_toList.mpr hzero
  have hmem : (l, (0 : Space (j.val + 1))) ∈
      termFactors (atlasChildTerms l (0 : Space j.val) children) := by
    have hf := atlasChild_factor_mem l (0 : Space j.val) hmem0
    rwa [snoc_zero_zero] at hf
  have hval : (S.valuation x).factor (l, (0 : Space (j.val + 1))) =
      S.factorValue x ⟨(l, 0), hmem⟩ := by
    unfold TaylorRoom.valuation
    dsimp
    rw [dite_eq_left hmem]
  rw [hval]
  unfold TaylorRoom.factorValue
  let band : Fin m := ⟨j.val + 1, hnext⟩
  let g := (C.backgroundAtlas l).raw sign ⟨band.castSucc, 0⟩
  let g' := C.background sign band l
  have hg_eq : g' = g := C.background_raw_identity sign band l
  let r' : g.Representative :=
    cast (congrArg LiftedFunction.Representative hg_eq) (S.room.background l)
  have htag_r' : g.tag r' = S.room.lift := by
    rw [cast_tag hg_eq (S.room.background l)]
    exact S.room.background_lift l
  have htag_fac : g.tag (S.factor ⟨(l, 0), hmem⟩) = S.room.lift :=
    S.factor_lift ⟨(l, 0), hmem⟩
  have hx_domain : x ∈ S.room.domain := ((S.mem_domain x).mp hx).1
  have hx_fac : x ∈ g.domain (S.factor ⟨(l, 0), hmem⟩) := ((S.mem_domain x).mp hx).2 ⟨(l, 0), hmem⟩
  have hx_r' : x ∈ g.domain r' := by
    rw [cast_domain hg_eq]
    exact ((S.room.mem_domain x).mp hx_domain).2 l
  have hover := g.overlap (S.factor ⟨(l, 0), hmem⟩) r' (htag_fac.trans htag_r'.symm) ⟨hx_fac, hx_r'⟩
  rw [hover]
  exact cast_value hg_eq (S.room.background l) x

private theorem child_zero_eq_next_zero_prefix {m : ℕ} (j : Fin m) (hnext : j.val + 1 < m) :
    PacketLabel.child j (0 : Space j.val) 0 =
      (⟨(⟨j.val + 1, hnext⟩ : Fin m).castSucc, (0 : Space (j.val + 1))⟩ :
        PacketLabel m) := by
  have coordinates : Fin.snoc (0 : Space j.val) (0 : ℝ) = (0 : Space (j.val + 1)) :=
    snoc_zero_zero
  exact congrArg (fun α : Space (j.val + 1) =>
    (⟨(⟨j.val + 1, hnext⟩ : Fin m).castSucc, α⟩ : PacketLabel m)) coordinates

private theorem private_nextBackground_eq_zero_of_absent_zero_child {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (sign : Bool) (j : Fin m) (hnext : j.val + 1 < m) (l : Fin m)
    (hzero : (0 : ℝ) ∉ (C.backgroundAtlas l).tree.children sign j 0) :
    ∀ r : (C.background sign ⟨j.val + 1, hnext⟩ l).Representative,
      ∀ x ∈ (C.background sign ⟨j.val + 1, hnext⟩ l).domain r,
        (C.background sign ⟨j.val + 1, hnext⟩ l).value r x = 0 := by
  have hlabel := child_zero_eq_next_zero_prefix j hnext
  have hbg :
      C.background sign ⟨j.val + 1, hnext⟩ l =
        (C.backgroundAtlas l).raw sign (PacketLabel.child j (0 : Space j.val) 0) :=
    (C.background_raw_identity sign ⟨j.val + 1, hnext⟩ l).trans
      (congrArg ((C.backgroundAtlas l).raw sign) hlabel.symm)
  exact hbg.symm ▸ (C.backgroundAtlas l).absent_raw sign j (0 : Space j.val) 0 hzero

private theorem absent_zero_child_of_not_mem_truncation {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {Q : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b Q ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {l : Fin m} {sign : Bool} {j : Fin m} {M : ℝ} {H : RateThreshold m} {K : ℝ}
    (P : UniformBackgroundTransition A E l sign j M H K)
    (hnot : (0 : ℝ) ∉ P.truncation.terms) :
    (0 : ℝ) ∉ (C.backgroundAtlas l).tree.children sign j 0 := by
  intro hchild
  have hmem : (0 : ℝ) ∈ P.truncation.terms :=
    (P.truncation.exact_terms 0).mpr ⟨hchild, P.cutoff_positive⟩
  exact hnot hmem

private theorem truncation_terms_nonneg {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {Q : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b Q ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {l : Fin m} {sign : Bool} {j : Fin m} {M : ℝ} {H : RateThreshold m} {K : ℝ}
    (P : UniformBackgroundTransition A E l sign j M H K)
    (a : ℝ) (ha : a ∈ P.truncation.terms) : 0 ≤ a :=
  C.background_nonnegative_children l sign j a ((P.truncation.exact_terms a).mp ha).1

private theorem toList_map_sum {α β : Type} [DecidableEq α] [AddCommMonoid β]
    (s : Finset α) (f : α → β) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  induction s using Finset.induction with
  | empty => simp [Finset.toList_empty]
  | insert a t ha ih =>
    have hperm := (Finset.toList_insert ha).map f
    rw [List.Perm.sum_eq hperm, List.map_cons, List.sum_cons, Finset.sum_insert ha, ih]

private theorem series_split {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {Q : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b Q ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (l : Fin m) (sign : Bool) (j : Fin m) (M : ℝ) (H : RateThreshold m) (K : ℝ)
    (P : UniformBackgroundTransition A E l sign j M H K)
    (hnext : j.val + 1 < m)
    (s : CurrentRoom C sign j)
    (S : TaylorRoom C sign ⟨j.val + 1, hnext⟩
      (atlasChildTerms l (0 : Space j.val) P.truncation.terms))
    (x : ComplexSpace (n + k)) (hx : x ∈ S.domain) :
    TaylorSeries.value (S.valuation x) (s.scaleValue j x)
        (atlasChildSeries l (0 : Space j.val) P.truncation.terms) =
      (C.background sign ⟨j.val + 1, hnext⟩ l).value (S.room.background l) x +
        TaylorSeries.value (S.valuation x) (s.scaleValue j x)
          (atlasChildSeries l (0 : Space j.val)
            (P.truncation.terms.filter fun a => 0 < a)) := by
  rw [atlasChildSeries_value_eq, atlasChildSeries_value_eq]
  rw [toList_map_sum, toList_map_sum]
  let g : ℝ → ℂ := fun a =>
    TaylorSeries.weight (s.scaleValue j x) a *
      (S.valuation x).factor (l, Fin.snoc (0 : Space j.val) a)
  change (∑ a ∈ P.truncation.terms, g a) =
    (C.background sign ⟨j.val + 1, hnext⟩ l).value (S.room.background l) x +
      ∑ a ∈ P.truncation.terms.filter fun a => 0 < a, g a
  by_cases hzero : (0 : ℝ) ∈ P.truncation.terms
  · have hterms : P.truncation.terms =
        insert 0 (P.truncation.terms.filter fun a => 0 < a) := by
      ext a
      simp only [Finset.mem_insert, Finset.mem_filter]
      constructor
      · intro ha
        have hnonneg := truncation_terms_nonneg P a ha
        rcases eq_or_lt_of_le hnonneg with rfl | hpos
        · exact Or.inl rfl
        · exact Or.inr ⟨ha, hpos⟩
      · rintro (rfl | ⟨ha, -⟩)
        · exact hzero
        · exact ha
    have hnot_pos : (0 : ℝ) ∉ P.truncation.terms.filter (fun a => 0 < a) := by simp
    have hsum : (∑ a ∈ P.truncation.terms, g a) =
        g 0 + ∑ a ∈ P.truncation.terms.filter (fun a => 0 < a), g a := by
      exact (congrArg (fun s => ∑ a ∈ s, g a) hterms).trans (Finset.sum_insert hnot_pos)
    rw [hsum]
    refine congrArg (· + ∑ a ∈ P.truncation.terms.filter fun a => 0 < a, g a) ?_
    dsimp [g]
    have hw : TaylorSeries.weight (s.scaleValue j x) 0 = 1 := by simp [TaylorSeries.weight]
    rw [hw, one_mul]
    rw [snoc_zero_zero]
    exact factor_zero_eq_background sign j hnext l P.truncation.terms hzero S x hx
  · have hfilter : (P.truncation.terms.filter fun a => 0 < a) = P.truncation.terms := by
      ext a
      simp only [Finset.mem_filter]
      constructor
      · intro h; exact h.1
      · intro ha
        have hnonneg := truncation_terms_nonneg P a ha
        have hne : a ≠ 0 := fun heq => hzero (heq ▸ ha)
        exact ⟨ha, lt_of_le_of_ne hnonneg hne.symm⟩
    have hsum : (∑ a ∈ P.truncation.terms, g a) =
        ∑ a ∈ P.truncation.terms.filter (fun a => 0 < a), g a :=
      congrArg (fun s => ∑ a ∈ s, g a) hfilter.symm
    rw [hsum]
    have hbg0 : (C.background sign ⟨j.val + 1, hnext⟩ l).value (S.room.background l) x = 0 := by
      have habsent := absent_zero_child_of_not_mem_truncation P hzero
      have hx_domain : x ∈ S.room.domain := ((S.mem_domain x).mp hx).1
      have hx_bg : x ∈ (C.background sign ⟨j.val + 1, hnext⟩ l).domain (S.room.background l) :=
        ((S.room.mem_domain x).mp hx_domain).2 l
      exact private_nextBackground_eq_zero_of_absent_zero_child C sign j hnext l habsent
        (S.room.background l) x hx_bg
    rw [hbg0, zero_add]



/-- The original transition remainder is the positive background increment
remainder. Use backgroundTransition_jet_eq_rooms; nonnegative children split
into zero and positive. At a retained zero child use background_zero_value and
matching next-room representatives. If zero is absent, cutoff_positive and
exact_terms show the zero child is absent from the original tree; absent_raw,
background_raw_identity at the next band and locality make the next background
zero near the input. Do not assume zero always belongs to the truncation.
Source: 04-calculus.tex:141–158,299–308,315–346. -/
theorem backgroundTransition_positive_jet_eq_rooms {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {Q : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b Q ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (l : Fin m) (sign : Bool) (j : Fin m) (M : ℝ) (H : RateThreshold m) (K : ℝ)
    (P : UniformBackgroundTransition A E l sign j M H K)
    (idx : ι) (hnext : j.val + 1 < m) {z : ℂ}
    (hz : z ∈ (A.test idx).admittedRegion H sign j .fringe)
    (s : CurrentRoom C sign j)
    (hs : s.lift = (E idx).lift sign j) (hxs : (A.test idx).input z ∈ s.domain)
    (S : TaylorRoom C sign ⟨j.val + 1, hnext⟩
      (atlasChildTerms l (0 : Space j.val) P.truncation.terms))
    (hS : S.room.lift = (E idx).lift sign ⟨j.val + 1, hnext⟩)
    (hxS : (A.test idx).input z ∈ S.domain) :
    ∀ word : List (ComplexDerivativeSlot (n + k)),
      (P.evaluation idx).jet word z = complexIndependentJet word
        (fun x => (C.background sign j l).value (s.background l) x -
          (C.background sign ⟨j.val + 1, hnext⟩ l).value (S.room.background l) x -
          TaylorSeries.value (S.valuation x) (s.scaleValue j x)
            (atlasChildSeries l (0 : Space j.val)
              (P.truncation.terms.filter fun a => 0 < a))) ((A.test idx).input z) := by
  intro word
  have hjet_full := private_backgroundTransition_jet_eq_rooms (E idx) l sign j
    P.truncation.terms (P.evaluation idx) hnext hz s hs hxs S hS hxS word
  rw [hjet_full]
  let f_full := fun x => (C.background sign j l).value (s.background l) x -
    TaylorSeries.value (S.valuation x) (s.scaleValue j x)
      (atlasChildSeries l (0 : Space j.val) P.truncation.terms)
  let f_pos := fun x => (C.background sign j l).value (s.background l) x -
    (C.background sign ⟨j.val + 1, hnext⟩ l).value (S.room.background l) x -
    TaylorSeries.value (S.valuation x) (s.scaleValue j x)
      (atlasChildSeries l (0 : Space j.val)
        (P.truncation.terms.filter fun a => 0 < a))
  have hev : f_full =ᶠ[𝓝 ((A.test idx).input z)] f_pos := by
    filter_upwards [S.domain_open.mem_nhds hxS] with x hx
    dsimp [f_full, f_pos]
    rw [series_split l sign j M H K P hnext s S x hx]
    ring
  exact (complexIndependentJet_eventuallyEq hev word).self_of_nhds


end Hilbert16.ExponentialMonomial
