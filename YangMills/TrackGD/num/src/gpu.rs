// Thin Vulkan compute layer. All buffers bound at 0..5; two descriptor sets (0: main links, 1: flowed links).
use ash::{vk,Device,Entry,Instance}; use std::ffi::CStr; use std::process::Command; use std::collections::HashMap;
pub struct Buf{pub b:vk::Buffer,pub m:vk::DeviceMemory,pub size:u64,pub p:*mut u8}
pub struct Gpu{_e:Entry,_i:Instance,pub d:Device,q:vk::Queue,cb:vk::CommandBuffer,fence:vk::Fence,mp:vk::PhysicalDeviceMemoryProperties,pl:vk::PipelineLayout,dl:vk::DescriptorSetLayout,dp:vk::DescriptorPool,pub name:String,open:bool,pub n:usize}
#[repr(C)]#[derive(Clone,Copy,Default)] pub struct Push{pub sweep:u32,pub parity:u32,pub off:u32,pub gx:u32,pub a:f32,pub b:f32,pub pmask:u32,pub seed:u32,pub lp:[u32;16]}
impl Gpu{
 pub fn new()->Gpu{unsafe{
  let e=Entry::load().unwrap(); let ai=vk::ApplicationInfo::default().api_version(vk::API_VERSION_1_3); let i=e.create_instance(&vk::InstanceCreateInfo::default().application_info(&ai),None).unwrap();
  let want=std::env::var("GD_GPU").unwrap_or("6600".into()); let mut pick=None;
  for p in i.enumerate_physical_devices().unwrap(){let pr=i.get_physical_device_properties(p); let n=CStr::from_ptr(pr.device_name.as_ptr()).to_string_lossy().to_string(); if n.contains(&want){pick=Some((p,n));}}
  let (p,name)=pick.expect("no matching GPU"); let qf=i.get_physical_device_queue_family_properties(p); let f=qf.iter().position(|q|q.queue_flags.contains(vk::QueueFlags::COMPUTE)&&!q.queue_flags.contains(vk::QueueFlags::GRAPHICS)).unwrap_or(0) as u32;
  let pri=[1.0f32]; let qi=[vk::DeviceQueueCreateInfo::default().queue_family_index(f).queue_priorities(&pri)]; let ft=vk::PhysicalDeviceFeatures::default().shader_float64(true).shader_int64(true);
  let d=i.create_device(p,&vk::DeviceCreateInfo::default().queue_create_infos(&qi).enabled_features(&ft),None).unwrap(); let q=d.get_device_queue(f,0);
  let cp=d.create_command_pool(&vk::CommandPoolCreateInfo::default().queue_family_index(f).flags(vk::CommandPoolCreateFlags::RESET_COMMAND_BUFFER),None).unwrap();
  let cb=d.allocate_command_buffers(&vk::CommandBufferAllocateInfo::default().command_pool(cp).level(vk::CommandBufferLevel::PRIMARY).command_buffer_count(1)).unwrap()[0]; let fence=d.create_fence(&vk::FenceCreateInfo::default(),None).unwrap();
  let bs:Vec<_>=(0..6).map(|k|vk::DescriptorSetLayoutBinding::default().binding(k).descriptor_type(vk::DescriptorType::STORAGE_BUFFER).descriptor_count(1).stage_flags(vk::ShaderStageFlags::COMPUTE)).collect();
  let dl=d.create_descriptor_set_layout(&vk::DescriptorSetLayoutCreateInfo::default().bindings(&bs),None).unwrap(); let dls=[dl]; let pr=[vk::PushConstantRange::default().stage_flags(vk::ShaderStageFlags::COMPUTE).size(std::mem::size_of::<Push>() as u32)];
  let pl=d.create_pipeline_layout(&vk::PipelineLayoutCreateInfo::default().set_layouts(&dls).push_constant_ranges(&pr),None).unwrap();
  let ps=[vk::DescriptorPoolSize::default().ty(vk::DescriptorType::STORAGE_BUFFER).descriptor_count(48)]; let dp=d.create_descriptor_pool(&vk::DescriptorPoolCreateInfo::default().max_sets(8).pool_sizes(&ps).flags(vk::DescriptorPoolCreateFlags::FREE_DESCRIPTOR_SET),None).unwrap();
  let mp=i.get_physical_device_memory_properties(p); Gpu{_e:e,_i:i,d,q,cb,fence,mp,pl,dl,dp,name,open:false,n:0}}}
 pub fn buf(&self,size:u64,host:bool)->Buf{unsafe{ let size=size.max(256); let u=vk::BufferUsageFlags::STORAGE_BUFFER|vk::BufferUsageFlags::TRANSFER_SRC|vk::BufferUsageFlags::TRANSFER_DST;
  let b=self.d.create_buffer(&vk::BufferCreateInfo::default().size(size).usage(u),None).unwrap(); let r=self.d.get_buffer_memory_requirements(b);
  let w=if host{vk::MemoryPropertyFlags::HOST_VISIBLE|vk::MemoryPropertyFlags::HOST_COHERENT|vk::MemoryPropertyFlags::HOST_CACHED}else{vk::MemoryPropertyFlags::DEVICE_LOCAL};
  let t=(0..self.mp.memory_type_count).find(|&k|r.memory_type_bits>>k&1==1&&self.mp.memory_types[k as usize].property_flags.contains(w)).unwrap();
  let m=self.d.allocate_memory(&vk::MemoryAllocateInfo::default().allocation_size(r.size).memory_type_index(t),None).unwrap(); self.d.bind_buffer_memory(b,m,0).unwrap();
  let p=if host{self.d.map_memory(m,0,size,vk::MemoryMapFlags::empty()).unwrap() as *mut u8}else{std::ptr::null_mut()}; Buf{b,m,size,p}}}
 pub fn free(&self,b:&Buf){unsafe{self.d.destroy_buffer(b.b,None);self.d.free_memory(b.m,None);}}
 pub fn set(&self,bs:[&Buf;6])->vk::DescriptorSet{unsafe{ let l=[self.dl]; let s=self.d.allocate_descriptor_sets(&vk::DescriptorSetAllocateInfo::default().descriptor_pool(self.dp).set_layouts(&l)).unwrap()[0];
  let inf:Vec<_>=bs.iter().map(|b|[vk::DescriptorBufferInfo::default().buffer(b.b).range(vk::WHOLE_SIZE)]).collect(); let w:Vec<_>=(0..6).map(|k|vk::WriteDescriptorSet::default().dst_set(s).dst_binding(k as u32).descriptor_type(vk::DescriptorType::STORAGE_BUFFER).buffer_info(&inf[k])).collect(); self.d.update_descriptor_sets(&w,&[]); s}}
 pub fn free_sets(&self,s:&[vk::DescriptorSet]){unsafe{self.d.free_descriptor_sets(self.dp,s).unwrap();}}
 pub fn pipe(&self,src:&str,defs:&[(String,String)],cache:&mut HashMap<String,vk::Pipeline>)->vk::Pipeline{unsafe{ let key=format!("{defs:?}"); if let Some(p)=cache.get(&key){return *p}
  let out=format!("/tmp/gd_{}.spv",std::process::id()); let mut c=Command::new("glslc"); c.args(["-O","--target-env=vulkan1.3","-fshader-stage=compute"]); for (k,v) in defs{c.arg(format!("-D{k}={v}"));} let r=c.args([src,"-o",&out]).output().unwrap(); if !r.status.success(){panic!("{}",String::from_utf8_lossy(&r.stderr))}
  let by=std::fs::read(&out).unwrap(); let _=std::fs::remove_file(&out); let code:Vec<u32>=by.chunks(4).map(|c|u32::from_le_bytes([c[0],c[1],c[2],c[3]])).collect(); let m=self.d.create_shader_module(&vk::ShaderModuleCreateInfo::default().code(&code),None).unwrap();
  let st=vk::PipelineShaderStageCreateInfo::default().stage(vk::ShaderStageFlags::COMPUTE).module(m).name(c"main"); let p=self.d.create_compute_pipelines(vk::PipelineCache::null(),&[vk::ComputePipelineCreateInfo::default().stage(st).layout(self.pl)],None).unwrap()[0]; self.d.destroy_shader_module(m,None); cache.insert(key,p); p}}
 fn start(&mut self){unsafe{ if !self.open{self.d.begin_command_buffer(self.cb,&vk::CommandBufferBeginInfo::default().flags(vk::CommandBufferUsageFlags::ONE_TIME_SUBMIT)).unwrap(); self.open=true;self.n=0;} }}
 fn bar(&self){unsafe{ let a=vk::AccessFlags::SHADER_READ|vk::AccessFlags::SHADER_WRITE|vk::AccessFlags::TRANSFER_READ|vk::AccessFlags::TRANSFER_WRITE|vk::AccessFlags::HOST_READ; let s=vk::PipelineStageFlags::COMPUTE_SHADER|vk::PipelineStageFlags::TRANSFER;
  self.d.cmd_pipeline_barrier(self.cb,s,s|vk::PipelineStageFlags::HOST,vk::DependencyFlags::empty(),&[vk::MemoryBarrier::default().src_access_mask(a).dst_access_mask(a)],&[],&[]);}}
 pub fn run(&mut self,p:vk::Pipeline,s:vk::DescriptorSet,mut pc:Push,groups:u32){unsafe{ self.start(); let (mut x,mut y)=(groups,1); while x>32768{assert!(x%2==0);x/=2;y*=2;} pc.gx=x;
  self.d.cmd_bind_pipeline(self.cb,vk::PipelineBindPoint::COMPUTE,p); self.d.cmd_bind_descriptor_sets(self.cb,vk::PipelineBindPoint::COMPUTE,self.pl,0,&[s],&[]);
  let b=std::slice::from_raw_parts(&pc as *const Push as *const u8,std::mem::size_of::<Push>()); self.d.cmd_push_constants(self.cb,self.pl,vk::ShaderStageFlags::COMPUTE,0,b); self.d.cmd_dispatch(self.cb,x,y,1); self.bar(); self.n+=1;}}
 pub fn copy(&mut self,a:&Buf,b:&Buf,size:u64){unsafe{ self.start(); self.d.cmd_copy_buffer(self.cb,a.b,b.b,&[vk::BufferCopy::default().size(size)]); self.bar();}}
 pub fn copyr(&mut self,a:&Buf,b:&Buf,off:u64,size:u64){unsafe{ self.start(); self.d.cmd_copy_buffer(self.cb,a.b,b.b,&[vk::BufferCopy::default().src_offset(off).dst_offset(off).size(size)]); self.bar();}}
 pub fn fill(&mut self,a:&Buf){unsafe{ self.start(); self.d.cmd_fill_buffer(self.cb,a.b,0,vk::WHOLE_SIZE,0); self.bar();}}
 pub fn flush(&mut self){unsafe{ if !self.open{return} self.d.end_command_buffer(self.cb).unwrap(); let c=[self.cb]; self.d.queue_submit(self.q,&[vk::SubmitInfo::default().command_buffers(&c)],self.fence).unwrap(); self.d.wait_for_fences(&[self.fence],true,u64::MAX).unwrap(); self.d.reset_fences(&[self.fence]).unwrap(); self.open=false;}}
}
