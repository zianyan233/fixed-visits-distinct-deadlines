import Slots

namespace MultiVisit

structure Scale where
  k : ℕ
  m : ℕ
  h : ℕ
  C : ℕ
  R : ℕ
  S : ℕ
  U : ℕ
  F : ℕ
  k4 : 4 ≤ k
  m4 : 4 ≤ m
  hp : 2 ≤ h
  hp' : h ≤ k-2
  span : k*C = 4*R
  bridge : k*S+h*m = 2*R
  left : h*C ≤ 2*R
  right : 2*R+16*m < (h+1)*C
  wide : (k+1)*m < S
  short : S+2*m < C
  endP : 2*S ≤ C
  after : C+36*m < 2*R
  middle : (k-2)*C < U
  land : U+30*m+6*m ≤ (k-2)*C+C
  late : 2*R+15*m < U
  pen : (k-1)*(C+36*m) ≤ F
  highX : k*(C+36*m) ≤ 2*U
  highZ : 4*R+30*m ≤ 2*U
  below : U+30*m ≤ F
  lowW : 6*R < 2*F
  highW : 2*F < 8*R
  evenU : U % 6 = 0
  evenW : 2*F % 6 = 0
  margin : 200*(10*k+2*(2*(k*m))+2)+200 ≤ 2*R
  start : 6*(10*k+2*(2*(k*m))+2)+6 ≤ 8*R-2*F

def build (k L : ℕ) (bk : 4 ≤ k) (l : 1 ≤ L) : Scale := by
  let m := k*L
  let h := k/2
  let C := 3000*(k*m)
  let R := 750*(k*(k*m))
  let S := 1500*(k*m)-h*L
  let U := (k-1)*C-36*m
  let F := (k-1)*(C+36*m)
  have h2 : 2*h ≤ k := by unfold h; omega
  have h3 : k ≤ 2*h+1 := by unfold h; omega
  have extra : k ≤ m := by simpa [m] using Nat.mul_le_mul_left k l
  have km : 4*m ≤ k*m := Nat.mul_le_mul_right m bk
  have marg : 4*(k*m) ≤ k*(k*m) := Nat.mul_le_mul_right _ bk
  have hl : h*L ≤ m := Nat.mul_le_mul_right L (by omega : h ≤ k)
  have kl : k*(h*L) = h*m := by unfold m; ring
  have c0 : C = 3000*(k*m) := rfl
  have r0 : R = 750*(k*(k*m)) := rfl
  have s0 : S+ h*L = 1500*(k*m) := by unfold S; omega
  have kc : k*C = 4*R := by unfold C R; ring
  have half : 2*(h*C) ≤ 4*R := by rw [←kc,←mul_assoc 2 h C]; exact Nat.mul_le_mul_right _ h2
  have rest : 4*R ≤ 2*(h*C)+C := by
    rw [←kc,←mul_assoc 2 h C]
    simpa only [one_mul,add_mul] using Nat.mul_le_mul_right C h3
  have sum : k*S+h*m = 2*R := by
    rw [←kl,←mul_add,s0]; unfold R; ring
  have upper : (k-1)*C + C = 4*R := by
    rw [←kc,Nat.sub_mul,Nat.one_mul]; omega
  have lower : (k-2)*C + 2*C = 4*R := by
    rw [←kc,Nat.sub_mul]; omega
  have u0 : U+36*m=(k-1)*C := by unfold U; omega
  have f0 : F=(k-1)*C+36*((k-1)*m) := by unfold F; ring
  have fm : (k-1)*m + m=k*m := by rw [Nat.sub_mul,Nat.one_mul]; omega
  have high : k*(C+36*m) = 4*R+36*(k*m) := by rw [←kc]; ring
  have cm : 6 ∣ C := ⟨500*(k*m),by unfold C; ring⟩
  have ac : 6 ∣ (k-1)*C := dvd_mul_of_dvd_right cm _
  have af : 6 ∣ F := dvd_mul_of_dvd_right (dvd_add cm (by exact ⟨6*m,by ring⟩)) _
  have eu : U%6=0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_sub ac (by exact ⟨6*m,by ring⟩))
  have ew : 2*F%6=0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right af _)
  have a0 : (h+1)*C=h*C+C := Nat.succ_mul _ _
  have a1 : (k+1)*m=k*m+m := Nat.succ_mul _ _
  exact ⟨k,m,h,C,R,S,U,F,bk,by omega,by omega,by omega,kc,sum,by omega,by omega,
    by omega,by omega,by omega,by omega,by omega,by omega,by omega,le_rfl,
    by omega,by omega,by omega,by omega,by omega,eu,ew,by omega,by omega⟩

#print axioms build
end MultiVisit
