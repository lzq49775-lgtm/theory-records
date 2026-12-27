import PulseThermal.TimingTable
import PulseThermal.Printed

/-! Short decimals for direct use. The denominators in order are
10^12, 10^10, 10^10, 10^10 and 10^9. -/

namespace PulseThermal.Table
open Grid

def display01 : Printed := ⟨999416744, 11061842, 9999938200, 9938200, 106185⟩
theorem display01_certified : display01.certified (v row01.d) :=
  print_sound row01_certified (by decide +kernel)

def display02 : Printed := ⟨4985743501, 55026517, 9998747996, 48747996, 502653⟩
theorem display02_certified : display02.certified (v row02.d) :=
  print_sound row02_certified (by decide +kernel)

def display03 : Printed := ⟨9944270068, 109488943, 9995540667, 95540667, 948895⟩
theorem display03_certified : display03.certified (v row03.d) :=
  print_sound row03_certified (by decide +kernel)

def display04 : Printed := ⟨24670486539, 270489853, 9976977873, 226977873, 2048986⟩
theorem display04_certified : display04.certified (v row04.d) :=
  print_sound row04_certified (by decide +kernel)

def display05 : Printed := ⟨48773092310, 533398684, 9923362835, 423362835, 3339869⟩
theorem display05_certified : display05.certified (v row05.d) :=
  print_sound row05_certified (by decide +kernel)

def display06 : Printed := ⟨72395158427, 791845440, 9848117032, 598117032, 4184545⟩
theorem display06_certified : display06.certified (v row06.d) :=
  print_sound row06_certified (by decide +kernel)

def display07 : Printed := ⟨95593315125, 1047277778, 9755609479, 755609479, 4727779⟩
theorem display07_certified : display07.certified (v row07.d) :=
  print_sound row07_certified (by decide +kernel)

def display08 : Printed := ⟨118408502992, 1300560287, 9648578561, 898578561, 5056030⟩
theorem display08_certified : display08.certified (v row08.d) :=
  print_sound row08_certified (by decide +kernel)

def display09 : Printed := ⟨140872329839, 1552265548, 9528929532, 1028929532, 5226556⟩
theorem display09_certified : display09.certified (v row09.d) :=
  print_sound row09_certified (by decide +kernel)

def display10 : Printed := ⟨184845061493, 2052451113, 9257127882, 1257127882, 5245112⟩
theorem display10_certified : display10.certified (v row10.d) :=
  print_sound row10_certified (by decide +kernel)

def display11 : Printed := ⟨227677325913, 2549965296, 8948269821, 1448269821, 4996531⟩
theorem display11_certified : display11.certified (v row11.d) :=
  print_sound row11_certified (by decide +kernel)

def display12 : Printed := ⟨269499167192, 3046040810, 8607570707, 1607570707, 4604082⟩
theorem display12_certified : display12.certified (v row12.d) :=
  print_sound row12_certified (by decide +kernel)

def display13 : Printed := ⟨296872468138, 3376339261, 8364489210, 1697822544, 4300594⟩
theorem display13_certified : display13.certified (v row13.d) :=
  print_sound row13_certified (by decide +kernel)

def display14 : Printed := ⟨310417220736, 3541421600, 8238438309, 1738438309, 4142161⟩
theorem display14_certified : display14.certified (v row14.d) :=
  print_sound row14_certified (by decide +kernel)

def display15 : Printed := ⟨350520816402, 4036563639, 7842957102, 1842957102, 3656365⟩
theorem display15_certified : display15.certified (v row15.d) :=
  print_sound row15_certified (by decide +kernel)

def display16 : Printed := ⟨389885797790, 4531746052, 7422135814, 1922135814, 3174606⟩
theorem display16_certified : display16.certified (v row16.d) :=
  print_sound row16_certified (by decide +kernel)

def display17 : Printed := ⟨428577221530, 5027136641, 6976018171, 1976018171, 2713665⟩
theorem display17_certified : display17.certified (v row17.d) :=
  print_sound row17_certified (by decide +kernel)

def display18 : Printed := ⟨466651375532, 5522832059, 6503691450, 2003691450, 2283207⟩
theorem display18_certified : display18.certified (v row18.d) :=
  print_sound row18_certified (by decide +kernel)

def display19 : Printed := ⟨504157332536, 6018883113, 6003198766, 2003198766, 1888312⟩
theorem display19_certified : display19.certified (v row19.d) :=
  print_sound row19_certified (by decide +kernel)

def display20 : Printed := ⟨541138167878, 6515311008, 5471340179, 1971340179, 1531102⟩
theorem display20_certified : display20.certified (v row20.d) :=
  print_sound row20_certified (by decide +kernel)

def display21 : Printed := ⟨553355124146, 6680871495, 5286310887, 1952977554, 1420484⟩
theorem display21_certified : display21.certified (v row21.d) :=
  print_sound row21_certified (by decide +kernel)

def display22 : Printed := ⟨577631926925, 7012117946, 4903323932, 1903323932, 1211796⟩
theorem display22_certified : display22.certified (v row22.d) :=
  print_sound row22_certified (by decide +kernel)

def display23 : Printed := ⟨613672402229, 7509294112, 4292192928, 1792192928, 929412⟩
theorem display23_certified : display23.certified (v row23.d) :=
  print_sound row23_certified (by decide +kernel)

def display24 : Printed := ⟨649289763966, 8006822308, 3627887820, 1627887820, 682232⟩
theorem display24_certified : display24.certified (v row24.d) :=
  print_sound row24_certified (by decide +kernel)

def display25 : Printed := ⟨684511075878, 8504681048, 2895685762, 1395685762, 468106⟩
theorem display25_certified : display25.certified (v row25.d) :=
  print_sound row25_certified (by decide +kernel)

def display26 : Printed := ⟨719360721002, 9002846618, 2073502135, 1073502135, 284663⟩
theorem display26_certified : display26.certified (v row26.d) :=
  print_sound row26_certified (by decide +kernel)

def display27 : Printed := ⟨753860755591, 9501294446, 1126985836, 626985836, 129446⟩
theorem display27_certified : display27.certified (v row27.d) :=
  print_sound row27_certified (by decide +kernel)

def display28 : Printed := ⟨770985999202, 9750616522, 590841471, 340841471, 61653⟩
theorem display28_certified : display28.certified (v row28.d) :=
  print_sound row28_certified (by decide +kernel)

def display29 : Printed := ⟨781222582647, 9900239431, 243681433, 143681433, 23944⟩
theorem display29_certified : display29.certified (v row29.d) :=
  print_sound row29_certified (by decide +kernel)

def display30 : Printed := ⟨787350905639, 9990023519, 24841266, 14841266, 2353⟩
theorem display30_certified : display30.certified (v row30.d) :=
  print_sound row30_certified (by decide +kernel)

end PulseThermal.Table
