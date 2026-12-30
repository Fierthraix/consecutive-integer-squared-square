import Std
namespace Progression
structure Seed where
  a : Nat
  k : Nat
  H : Nat
  P : Nat
  e : Nat
  f : Nat
  a_low : 1 ≤ a
  a_high : a < 2^1599999
  k_low : 3*2^999999 ≤ k
  k_high : k ≤ 25*2^999996
  H_low : 2^2000000 ≤ H
  H_high : H ≤ 3*2^1999999
  P_low : 1 ≤ P
  P_high : P ≤ 2^842000
  e_high : e ≤ 2^430000
  f_high : f ≤ 2^845000
  constant : 12*H^2+1 = 3*(2*a+k^2+1)^2+k^4
  linear : 24*H*f = 6*(2*a+k^2+1)*(2*e+P)+2*k^2*P
  quadratic : 12*f^2 = 3*(2*e+P)^2+P^2
end Progression
