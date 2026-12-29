import Hilbert16.Blueprint.FlagCalculus.RawTaylorFibers
import Hilbert16.Blueprint.FlagCalculus.JointUnknownJets
import Hilbert16.Blueprint.FlagCalculus.LiftedOwningCoefficients
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
/-!
# Actual finite Taylor coefficients of original raw functions

Every representative uses exactly the finite original child and implicit
coefficient functions read by its owning Taylor fiber. The independent
unknown is retained until the later outer graph substitution.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} (P : OrdinaryImplicitProblem Tag F n q b root)
  (C : RawCoefficientFamily Tag m (n + q) k (Fin.append b root)) (sign : Bool) (band : Fin m)
  (oldPrefix : Space band.val) (g : ℝ)

abbrev OwningRawTaylorIndex :=
  ↥(rawOwningTaylorFiber C.tree (fullOwningSeeds P sign band) sign band oldPrefix g)

/-- A finite actual room at one original retained determination. Only
the finitely many factors of the complete coefficient fiber are chosen.
Source: 04-calculus.tex:1068–1087. -/
structure OwningRawTaylorRepresentative where
  lift : Tag
  raw : ∀ p : OwningRawTaylorIndex P C sign band oldPrefix g,
    (C.raw sign (PacketLabel.child band oldPrefix (ofLex p.val.1).1)).Representative
  raw_lift : ∀ p, (C.raw sign (PacketLabel.child band oldPrefix (ofLex p.val.1).1)).tag (raw p) = lift
  increment : ∀ (p : OwningRawTaylorIndex P C sign band oldPrefix g)
    (t : Fin p.val.2.length) (i : Fin q),
    (liftedOwningCoefficient P sign band (ofLex (p.val.2.get t)).1 i).Representative
  increment_lift : ∀ p t i,
    (liftedOwningCoefficient P sign band (ofLex (p.val.2.get t)).1 i).tag (increment p t i) = lift

namespace OwningRawTaylorRepresentative

variable {P C sign band oldPrefix g}
  (R : OwningRawTaylorRepresentative P C sign band oldPrefix g)

/-- The domain is the actual finite intersection of all factor rooms. -/
def domain : Set (ComplexSpace ((n + q) + k)) :=
  ⋂ p : OwningRawTaylorIndex P C sign band oldPrefix g,
    (C.raw sign (PacketLabel.child band oldPrefix (ofLex p.val.1).1)).domain (R.raw p) ∩
      ⋂ t : Fin p.val.2.length, ⋂ i : Fin q,
        (liftedOwningCoefficient P sign band (ofLex (p.val.2.get t)).1 i).domain (R.increment p t i)

theorem mem_domain (v : ComplexSpace ((n + q) + k)) :
    v ∈ R.domain ↔ ∀ p : OwningRawTaylorIndex P C sign band oldPrefix g,
      v ∈ (C.raw sign (PacketLabel.child band oldPrefix (ofLex p.val.1).1)).domain (R.raw p) ∧
        ∀ t i, v ∈ (liftedOwningCoefficient P sign band (ofLex (p.val.2.get t)).1 i).domain
          (R.increment p t i) := by
  simp only [domain, Set.mem_iInter, Set.mem_inter_iff]

theorem domain_open : IsOpen R.domain :=
  isOpen_iInter_of_finite fun p =>
    ((C.raw sign (PacketLabel.child band oldPrefix (ofLex p.val.1).1)).domain_open (R.raw p)).inter
      (isOpen_iInter_of_finite fun t => isOpen_iInter_of_finite fun i =>
        (liftedOwningCoefficient P sign band (ofLex (p.val.2.get t)).1 i).domain_open (R.increment p t i))

/-- One factorial-normalized Taylor contribution, with all ordered
correction slots and coordinate colors retained. -/
def weight (p : OwningRawTaylorIndex P C sign band oldPrefix g)
    (v : ComplexSpace ((n + q) + k)) : ℂ :=
  ∑ color : Fin p.val.2.length → Fin q,
    ((1 / (p.val.2.length.factorial : ℂ)) * originalUnknownJet
      (C.raw sign (PacketLabel.child band oldPrefix (ofLex p.val.1).1)) (R.raw p)
      (List.ofFn color) v) *
      ∏ t, (liftedOwningCoefficient P sign band (ofLex (p.val.2.get t)).1 (color t)).value
        (R.increment p t (color t)) v

/-- The coefficient is a finite actual function, not an unevaluated
predicate or an infinite numerical series. -/
def value (v : ComplexSpace ((n + q) + k)) : ℂ :=
  ∑ p : OwningRawTaylorIndex P C sign band oldPrefix g, R.weight p v

theorem smooth : ContDiffOn ℝ (⊤ : ℕ∞) R.value R.domain := by
  classical
  unfold value weight
  apply ContDiffOn.sum
  intro p _
  apply ContDiffOn.sum
  intro color _
  apply ContDiffOn.mul
  · exact contDiffOn_const.mul ((originalUnknownJet_smooth _ (R.raw p) (List.ofFn color)).mono
      (fun v hv => ((R.mem_domain v).mp hv p).1))
  · apply contDiffOn_prod
    intro t _
    exact ((liftedOwningCoefficient P sign band (ofLex (p.val.2.get t)).1 (color t)).smooth
      (R.increment p t (color t))).mono (fun v hv => ((R.mem_domain v).mp hv p).2 t (color t))

/-- Original same-lift scalar overlap and intrinsic unknown jets glue
all finite actual coefficient representatives. -/
theorem overlap (T : OwningRawTaylorRepresentative P C sign band oldPrefix g)
    (htag : R.lift = T.lift) : Set.EqOn R.value T.value (R.domain ∩ T.domain) := by
  classical
  intro v hv
  unfold value weight
  apply Finset.sum_congr rfl
  intro p _
  have hr := (R.mem_domain v).mp hv.1 p
  have ht := (T.mem_domain v).mp hv.2 p
  apply Finset.sum_congr rfl
  intro color _
  apply congrArg₂ (fun x y : ℂ => x * y)
  · exact congrArg (fun x => (1 / (p.val.2.length.factorial : ℂ)) * x)
      (originalUnknownJet_overlap _ (R.raw p) (T.raw p)
        ((R.raw_lift p).trans (htag.trans (T.raw_lift p).symm)) (List.ofFn color) ⟨hr.1, ht.1⟩)
  · apply Finset.prod_congr rfl
    intro t _
    exact (liftedOwningCoefficient P sign band (ofLex (p.val.2.get t)).1 (color t)).overlap
      (R.increment p t (color t)) (T.increment p t (color t))
      ((R.increment_lift p t (color t)).trans (htag.trans (T.increment_lift p t (color t)).symm))
      ⟨hr.2 t (color t), ht.2 t (color t)⟩

end OwningRawTaylorRepresentative

/-- Fixed actual Taylor coefficients of an arbitrary original raw
prefix, formed before any outer-root or path substitution.
Source: 04-calculus.tex:1068–1087,1089–1105. -/
def liftedRawOwningTaylorCoefficient : LiftedFunction Tag ((n + q) + k) where
  Representative := OwningRawTaylorRepresentative P C sign band oldPrefix g
  tag := OwningRawTaylorRepresentative.lift
  domain := OwningRawTaylorRepresentative.domain
  domain_open := OwningRawTaylorRepresentative.domain_open
  value := OwningRawTaylorRepresentative.value
  smooth := OwningRawTaylorRepresentative.smooth
  overlap := fun R T htag => R.overlap T htag

end Hilbert16.Blueprint
