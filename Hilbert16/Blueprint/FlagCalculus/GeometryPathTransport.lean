import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
/-! # Transport of actual angular geometry along equal free paths -/

namespace Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k} {P Q : FreePath F}

/-- Equality of the whole free path transports its dependent geometry. -/
def AngularGeometry.changePath (G : AngularGeometry P) (h : P = Q) : AngularGeometry Q := h ▸ G

@[simp] theorem AngularGeometry.changePath_room (G : AngularGeometry P) (h : P = Q) :
    (G.changePath h).room = G.room := by cases h; rfl

@[simp] theorem AngularGeometry.changePath_commonStart (G : AngularGeometry P) (h : P = Q) :
    (G.changePath h).commonStart = G.commonStart := by cases h; rfl

@[simp] theorem AngularGeometry.changePath_epsilon (G : AngularGeometry P) (h : P = Q) :
    (G.changePath h).epsilon = G.epsilon := by cases h; rfl

@[simp] theorem AngularGeometry.changePath_jetOrder (G : AngularGeometry P) (h : P = Q) :
    (G.changePath h).jetOrder = G.jetOrder := by cases h; rfl

@[simp] theorem AngularGeometry.changePath_sideWeight (G : AngularGeometry P) (h : P = Q) :
    (G.changePath h).sideWeight = G.sideWeight := by cases h; rfl

@[simp] theorem AngularGeometry.changePath_sidePower (G : AngularGeometry P) (h : P = Q) :
    (G.changePath h).sidePower = G.sidePower := by cases h; rfl

@[simp] theorem AngularGeometry.changePath_constant (G : AngularGeometry P) (h : P = Q) :
    (G.changePath h).constant = G.constant := by cases h; rfl

@[simp] theorem AngularGeometry.changePath_error (G : AngularGeometry P) (h : P = Q) :
    (G.changePath h).error = G.error := by cases h; rfl

@[simp] theorem AngularGeometry.changePath_polylogPower (G : AngularGeometry P) (h : P = Q) :
    (G.changePath h).polylogPower = G.polylogPower := by cases h; rfl

@[simp] theorem AngularGeometry.changePath_bufferPower (G : AngularGeometry P) (h : P = Q) :
    (G.changePath h).bufferPower = G.bufferPower := by cases h; rfl

@[simp] theorem AngularGeometry.changePath_background (G : AngularGeometry P) (h : P = Q)
    (sign : Bool) (j : Fin m) :
    ((G.changePath h).determination sign j).background = (G.determination sign j).background := by
  cases h
  rfl

@[simp] theorem AngularGeometry.changePath_logarithm (G : AngularGeometry P) (h : P = Q)
    (sign : Bool) (j : Fin m) :
    ((G.changePath h).determination sign j).logarithm = (G.determination sign j).logarithm := by
  cases h
  rfl

#print axioms AngularGeometry.changePath

end Hilbert16.Blueprint
