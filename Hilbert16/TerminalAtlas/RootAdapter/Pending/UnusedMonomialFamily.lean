import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ExponentialMonomial.TaylorChildren
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorTree
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.LateralMonomial
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PassiveMonomialTerminal
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedCoreFamily
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedRawFamily
/-! # The displayed monomial at a node of zero exponent

On a chart the backgrounds are functions of the ordinary input. They have the
zero child only, so the successive band expansions of a monomial have one term
along its exponent and none elsewhere. All bands and determinations read the
same scales. At a node of zero exponent the raw function of the zero child is
therefore that of the parent.
Source: `04-calculus.tex:141–158,315–354,1107–1137`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.ExponentialMonomial

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OneRateLayers

open private onPath_child_eq_of_zero_children from Hilbert16.TerminalAtlas.RootAdapter.Pending.PassiveMonomialTerminal

section Terms

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
  (zero : ∀ l sign j α, (C.backgroundAtlas l).tree.children sign j α = {0}) (γ : Space m) (sign : Bool)

include zero in
/-- Off its exponent the monomial has no term. Source: `04-calculus.tex:337–354`. -/
theorem labelTerms_offPath : ∀ (d : ℕ) (hd : d ≤ m) (α : Space d), α ≠ prefixOf γ d hd →
    labelTerms C γ sign d hd α = []
  | 0, _, α => fun off => (off (funext fun i => i.elim0)).elim
  | d + 1, hd, α => fun off => by
    by_cases before : Fin.init α = prefixOf γ d (Nat.le_of_succ_le hd)
    · by_contra present
      refine off ?_
      have member : α (Fin.last d) ∈ taylorChildren C γ sign ⟨d,hd⟩ (PacketLabel.takePrefix γ ⟨d,hd⟩) := by
        change BandExpansion.childTerms F _ _ _ _ (labelTerms C γ sign d (Nat.le_of_succ_le hd) (prefixOf γ d (Nat.le_of_succ_le hd))) ≠ []
        rw [← before]
        exact present
      have last := onPath_child_eq_of_zero_children C zero γ sign ⟨d,hd⟩ member
      calc α = Fin.snoc (Fin.init α) (α (Fin.last d)) := (Fin.snoc_init_self α).symm
        _ = Fin.snoc (Fin.init (prefixOf γ (d + 1) hd)) (prefixOf γ (d + 1) hd (Fin.last d)) := by
          rw [before,last]
          rfl
        _ = prefixOf γ (d + 1) hd := Fin.snoc_init_self _
    · change BandExpansion.childTerms F _ _ _ _ (labelTerms C γ sign d (Nat.le_of_succ_le hd) (Fin.init α)) = []
      rw [labelTerms_offPath d (Nat.le_of_succ_le hd) (Fin.init α) before]
      rfl

include zero in
/-- The children of a prefix are the next exponent along the monomial.
Source: `04-calculus.tex:337–354`. -/
theorem mem_taylorChildren_iff (j : Fin m) (α : Space j.val) (c : ℝ) :
    c ∈ taylorChildren C γ sign j α ↔ α = PacketLabel.takePrefix γ j ∧ c = γ j := by
  constructor
  · intro member
    have along : α = PacketLabel.takePrefix γ j := by
      by_contra off
      refine member ?_
      change BandExpansion.childTerms F _ _ _ _ (labelTerms C γ sign j.val j.isLt.le α) = []
      rw [labelTerms_offPath C zero γ sign j.val j.isLt.le α off]
      rfl
    subst along
    exact ⟨rfl,onPath_child_eq_of_zero_children C zero γ sign j member⟩
  · rintro ⟨rfl,rfl⟩
    have terms := labelTerms_onPath C γ sign (j.val + 1) j.isLt
    change labelTerms C γ sign (j.val + 1) j.isLt (prefixOf γ (j.val + 1) j.isLt) ≠ []
    rw [terms]
    exact List.cons_ne_nil _ _

end Terms

section Chart

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {E : FlagChartExtension D} {reg : FlagChartRegular E} (C : PacketCore (FlagLift F) F n b)
  (atlas : C.backgroundAtlas = flagFrameBackgroundAtlas E reg)

include atlas in
/-- A chart background has the zero child only. Source: `04-calculus.tex:141–158`. -/
theorem chart_background_children (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) :
    (C.backgroundAtlas l).tree.children sign j α = {0} := by
  rw [atlas]
  rfl

include atlas in
/-- Every band and determination reads the same chart background.
Source: `04-calculus.tex:141–158`. -/
theorem chart_background_value {sign : Bool} {band : Fin m} (R : CurrentRoom C sign band) (l : Fin m)
    (x : ComplexSpace (n + k)) :
    (C.background sign band l).value (R.background l) x = E.background (complexOrdinaryPart x) l := by
  generalize R.background l = r
  revert r
  rw [C.background_raw_identity,atlas]
  intro r
  change (if (0 : Space band.val) = 0 then E.background (complexOrdinaryPart x) l else 0) = _
  exact ite_eq_left rfl

include atlas in
/-- Every band and determination reads the same scales, hence the same
monomial. Source: `04-calculus.tex:141–158,315–336`. -/
theorem chart_monomialValue {sign sign' : Bool} {band band' : Fin m} (R : CurrentRoom C sign band)
    (S : CurrentRoom C sign' band') {γ γ' : Space m} (same : γ = γ') {x : ComplexSpace (n + k)}
    (hr : x ∈ R.domain) (hs : x ∈ S.domain) : R.monomialValue γ x = S.monomialValue γ' x := by
  subst same
  refine congrArg Complex.exp (congrArg Neg.neg (Finset.sum_congr rfl fun i _ => congrArg ((γ i : ℂ) * ·) ?_))
  refine triangular_scales_unique (F := F)
    (fun i => (C.logarithm sign band i).value (R.logarithm i) x)
    (fun i => (C.logarithm sign' band' i).value (S.logarithm i) x)
    (fun i => (C.background sign band i).value (R.background i) x)
    (fun i => (C.background sign' band' i).value (S.background i) x)
    (fun l => ((R.flag_equations x hr).1 l).trans ((S.flag_equations x hs).1 l).symm)
    (R.flag_equations x hr).2 (S.flag_equations x hs).2 ?_ i
  funext l
  exact (chart_background_value C atlas R l x).trans (chart_background_value C atlas S l x).symm

private theorem tailExponent_succ {γ : Space m} {j : Fin m} (unused : γ j = 0) (later : j.val + 1 < m) :
    tailExponent γ ⟨j.val + 1,later⟩ = tailExponent γ j := by
  funext i
  unfold tailExponent
  by_cases early : i < j
  · rw [ite_eq_left early,ite_eq_left (Fin.lt_def.mpr (Nat.lt_succ_of_lt (Fin.lt_def.mp early)))]
  · rw [ite_eq_right early]
    by_cases here : i = j
    · subst here
      rw [ite_eq_left (Fin.lt_def.mpr (Nat.lt_succ_self _)),unused]
    · refine ite_eq_right fun before => ?_
      have after : i.val < j.val + 1 := Fin.lt_def.mp before
      exact here (Fin.ext (by have := mt Fin.lt_def.mpr early; omega))

private theorem tailExponent_final {γ : Space m} {j : Fin m} (unused : γ j = 0) (final : j.val + 1 = m) :
    tailExponent γ j = 0 := by
  funext i
  unfold tailExponent
  by_cases early : i < j
  · exact ite_eq_left early
  · have here : i = j := Fin.ext (by have := mt Fin.lt_def.mpr early; have := i.isLt; omega)
    subst here
    exact (ite_eq_right early).trans unused

variable (γ : Space m) (coeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
  (rep : ∀ sign j i, OrdinaryCoefficient n b (coeff sign j i))

/-- Along the exponent a nonterminal raw function is the tail monomial in one
of the current rooms. Source: `04-calculus.tex:337–354`. -/
theorem displayedCore_raw_onPath (sign : Bool) (j : Fin m)
    (r : ((displayedCore F C γ coeff rep).raw sign ⟨j.castSucc,PacketLabel.takePrefix γ j⟩).Representative)
    {x : ComplexSpace (n + k)}
    (hr : x ∈ ((displayedCore F C γ coeff rep).raw sign ⟨j.castSucc,PacketLabel.takePrefix γ j⟩).domain r) :
    ∃ (sign' : Bool) (band : Fin m) (R : CurrentRoom C sign' band), x ∈ R.domain ∧
      ((displayedCore F C γ coeff rep).raw sign ⟨j.castSucc,PacketLabel.takePrefix γ j⟩).value r x =
        R.monomialValue (tailExponent γ j) x := by
  revert r
  change ∀ r : (displayedRaw F C γ coeff rep sign ⟨j.castSucc,PacketLabel.takePrefix γ j⟩).Representative,
    x ∈ (displayedRaw F C γ coeff rep sign ⟨j.castSucc,PacketLabel.takePrefix γ j⟩).domain r →
      ∃ (sign' : Bool) (band : Fin m) (R : CurrentRoom C sign' band), x ∈ R.domain ∧
        (displayedRaw F C γ coeff rep sign ⟨j.castSucc,PacketLabel.takePrefix γ j⟩).value r x =
          R.monomialValue (tailExponent γ j) x
  by_cases root : j.val = 0
  · rw [displayedRaw_of_root F C γ coeff rep sign _ root,tailExponent_root γ j root]
    exact fun r hr => ⟨r.1,C.firstBand,r.2,hr,rfl⟩
  · rw [displayedRaw_of_tail F C γ coeff rep sign _ root (Nat.ne_of_lt j.isLt) (fun _ => rfl)]
    exact fun r hr => ⟨sign,j,r,hr,rfl⟩

include atlas in
/-- The raw clauses of a displayed monomial at a node of zero exponent.
Source: `04-calculus.tex:315–354,1107–1137`. -/
theorem displayedCore_unusedFamily {j : Fin m} (unused : γ j = 0) (O : Set (ComplexSpace n)) :
    UnusedFamily (displayedCore F C γ coeff rep).coefficientFamily O j := by
  have zero := chart_background_children C atlas
  have children (sign : Bool) (α : Space j.val) (c : ℝ) :
      c ∈ (displayedCore F C γ coeff rep).tree.children sign j α ↔ α = PacketLabel.takePrefix γ j ∧ c = γ j :=
    mem_taylorChildren_iff C zero γ sign j α c
  have series (sign : Bool) (ν : Space m) :
      ((displayedCore F C γ coeff rep).tree.array sign).coeff (exponentOfCoordinates m ν) =
        if ν = γ then 1 else 0 := by
    have read := congrArg (fun h => h.coeff (exponentOfCoordinates m ν))
      (taylorTree_series_of_zero_background_children C zero γ sign)
    refine read.trans ?_
    by_cases same : ν = γ
    · subst same
      rw [ite_eq_left rfl]
      exact HahnSeries.coeff_single_same _ _
    · rw [ite_eq_right same]
      refine HahnSeries.coeff_single_of_ne fun equal => same ?_
      have := congrArg (exponentCoordinates m) equal
      rwa [exponentCoordinates_ofCoordinates,exponentCoordinates_ofCoordinates] at this
  refine UnusedFamily.of_core _ (fun sign α gone r x hx _ => ?_) (fun later sign α c known r s x hr hs _ => ?_)
    (fun final sign α known => ?_) (fun _ sign ν nonzero => ?_)
  · have off : α ≠ PacketLabel.takePrefix γ j := fun along => gone ((children sign α 0).mpr ⟨along,unused.symm⟩)
    have root : j.val ≠ 0 := fun root => off (funext fun i => absurd i.isLt (by omega))
    have disagree : ¬ labelAgrees γ (⟨j.castSucc,α⟩ : PacketLabel m) := fun agrees => off (funext agrees)
    revert r
    change ∀ r : (displayedRaw F C γ coeff rep sign ⟨j.castSucc,α⟩).Representative,
      x ∈ (displayedRaw F C γ coeff rep sign ⟨j.castSucc,α⟩).domain r →
        (displayedRaw F C γ coeff rep sign ⟨j.castSucc,α⟩).value r x = 0
    rw [displayedRaw_of_offPath F C γ coeff rep sign _ root (Nat.ne_of_lt j.isLt) disagree]
    have none := labelTerms_offPath C zero γ sign j.val j.isLt.le α off
    change ∀ r : (taylorLifted C sign j (labelTerms C γ sign j.val _ α)).Representative,
      x ∈ (taylorLifted C sign j (labelTerms C γ sign j.val _ α)).domain r →
        (taylorLifted C sign j (labelTerms C γ sign j.val _ α)).value r x = 0
    rw [none]
    exact fun _ _ => rfl
  · obtain ⟨along,same⟩ := (children sign α c).mp known
    subst along
    subst same
    rw [ite_eq_left unused]
    obtain ⟨sign',band,R,hR,parent⟩ := displayedCore_raw_onPath C γ coeff rep sign j r hr
    rw [parent]
    have label : PacketLabel.child j (PacketLabel.takePrefix γ j) (γ j) =
        ⟨(⟨j.val + 1,later⟩ : Fin m).castSucc,PacketLabel.takePrefix γ ⟨j.val + 1,later⟩⟩ :=
      congrArg (Sigma.mk _) (Fin.snoc_init_self (PacketLabel.takePrefix γ ⟨j.val + 1,later⟩))
    revert s
    rw [label]
    intro s hs
    obtain ⟨sign'',band',S,hS,child⟩ := displayedCore_raw_onPath C γ coeff rep sign ⟨j.val + 1,later⟩ s hs
    exact child.trans (chart_monomialValue C atlas S R (tailExponent_succ unused later) hS hR)
  · obtain ⟨along,_⟩ := (children sign α 0).mp known
    subst along
    have exponent : zeroExtension j (PacketLabel.takePrefix γ j) = γ := by
      funext i
      by_cases early : i.val < j.val
      · simp [zeroExtension,early,PacketLabel.takePrefix]
      · have here : i = j := Fin.ext (by have := i.isLt; omega)
        subst here
        simp [zeroExtension,unused]
    have one : ((displayedCore F C γ coeff rep).tree.array sign).coeff
        (exponentOfCoordinates m (zeroExtension j (PacketLabel.takePrefix γ j))) = 1 := by
      rw [series,ite_eq_left exponent]
    have constant : ∃ Λ : OrdinaryCoefficient n b (1 : ComplexOrdinaryGerm b),
        Λ.domain = univ ∧ Λ.value = fun _ => 1 :=
      ⟨⟨univ,isOpen_univ,mem_univ _,fun _ => 1,analyticOnNhd_const,rfl⟩,rfl,rfl⟩
    rw [one]
    obtain ⟨Λ,domain,value⟩ := constant
    refine ⟨Λ,domain ▸ subset_univ _,fun r x hr _ => ?_⟩
    obtain ⟨sign',band,R,_,parent⟩ := displayedCore_raw_onPath C γ coeff rep sign j r hr
    refine parent.trans ?_
    rw [value,tailExponent_final unused final]
    simp [CurrentRoom.monomialValue]
  · rw [series,ite_eq_right]
    exact fun same => nonzero (same ▸ unused)

/-- The backgrounds of a packet are those of one extension of the chart.
Source: `04-calculus.tex:95–109`. -/
def _root_.Hilbert16.CleanRoom.AtlasFrame {Tag : Type} (D : RealFlagCoordinates F n b) (C : PacketCore Tag F n b) :
    Prop :=
  Tag = FlagLift F ∧ ∃ (E : FlagChartExtension D) (reg : FlagChartRegular E),
    HEq C.backgroundAtlas (flagFrameBackgroundAtlas E reg)

theorem _root_.Hilbert16.CleanRoom.RootFrame.atlasFrame {Tag : Type} {C : PacketCore Tag F n b}
    (frame : CleanRoom.RootFrame D C) : CleanRoom.AtlasFrame D C := by
  obtain ⟨tag,E,reg,_,atlas,_⟩ := frame
  exact ⟨tag,E,reg,atlas⟩

/-- On a chart frame a monomial does not use the nodes of zero exponent.
Source: `04-calculus.tex:315–354,1107–1137`. -/
theorem displayedCore_rawUnused {Tag : Type} {m₀ : ℕ} {node : Fin m₀ ↪o Fin m} {C : PacketCore Tag F n b}
    (frame : CleanRoom.AtlasFrame D C) (γ : Space m) (coeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (rep : ∀ sign j i, OrdinaryCoefficient n b (coeff sign j i)) (unused : ∀ j, j ∉ range node → γ j = 0)
    (O : Set (ComplexSpace n)) : RawUnused node (displayedCore F C γ coeff rep).coefficientFamily O := by
  obtain ⟨tag,E,reg,atlas⟩ := frame
  subst tag
  exact fun j inserted => displayedCore_unusedFamily C (eq_of_heq atlas) γ coeff rep (unused j inserted) O

/-- The operands of a tuple have the chart backgrounds of its carrier.
Source: `04-calculus.tex:95–109,245–264`. -/
theorem _root_.Hilbert16.CleanRoom.RootFrame.of_operand {Tag : Type} {s : ℕ} {C : PacketCore Tag F n b}
    (frame : CleanRoom.RootFrame D C) (A : PacketTuple C s) (i : Fin s) : CleanRoom.AtlasFrame D (A.core i) := by
  obtain ⟨tag,E,reg,_,atlas,_⟩ := frame
  exact ⟨tag,E,reg,(heq_of_eq (A.backgroundAtlas i)).trans atlas⟩

#print axioms displayedCore_unusedFamily
#print axioms displayedCore_rawUnused

end Chart

end Hilbert16.ExponentialMonomial
